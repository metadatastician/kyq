// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
//! Kernels of the native parser, with Pearlite contracts: resource accounting,
//! the duplicate-key decision for one mapping, and the value store of one
//! document ([`tree`]).
use creusot_std::prelude::*;

pub mod tree;

/// Consume a bounded amount without integer overflow.
#[ensures(match result {
    Some(total) => total@ == used@ + additional@ && total <= limit,
    None => used@ + additional@ > limit@
})]
pub fn consume(used: usize, additional: usize, limit: usize) -> Option<usize> {
    if used <= limit && additional <= limit - used {
        Some(used + additional)
    } else {
        None
    }
}

/// The deep models in `s` rise strictly, so no two of them are equal.
#[logic(open)]
pub fn strictly_sorted<T: OrdLogic>(s: Seq<T>) -> bool {
    pearlite! { forall<i, j> 0 <= i && i < j && j < s.len() ==> s[i] < s[j] }
}

/// Admit `key` to the keys already accepted for one mapping.
///
/// `keys` stays strictly sorted, so it never holds two equal keys. The key is
/// admitted, and true returned, exactly when no equal key was there before;
/// otherwise `keys` is unchanged and the caller refuses the mapping.
#[requires(strictly_sorted(keys.deep_model()))]
#[ensures(strictly_sorted((^keys).deep_model()))]
#[ensures(result == !keys.deep_model().contains(key.deep_model()))]
#[ensures(result ==> exists<i> 0 <= i && i <= keys.deep_model().len()
    && (^keys).deep_model() == keys.deep_model().insert(i, key.deep_model()))]
#[ensures(!result ==> (^keys).deep_model() == keys.deep_model())]
pub fn admit_key<T>(keys: &mut Vec<T>, key: T) -> bool
where
    T: Ord + DeepModel,
    T::DeepModelTy: OrdLogic,
{
    let _before = snapshot!(keys.deep_model());
    let _k = snapshot!(key.deep_model());
    match keys.binary_search(&key) {
        Ok(_) => false,
        Err(at) => {
            proof_assert! { 0 <= at@ && at@ <= _before.len() };
            keys.insert(at, key);
            // Hints for the solvers: the new keys are the old ones with `key`
            // at `at`, and every old key below `at` is smaller than it and
            // every old key from `at` on is larger.
            proof_assert! { keys.deep_model().len() == _before.len() + 1 };
            proof_assert! { forall<j> 0 <= j && j < at@ ==> keys.deep_model()[j] == _before[j] };
            proof_assert! { keys.deep_model()[at@] == *_k };
            proof_assert! { forall<j> at@ < j && j <= _before.len() ==> keys.deep_model()[j] == _before[j - 1] };
            proof_assert! { keys.deep_model().ext_eq(_before.insert(at@, *_k)) };
            proof_assert! { strictly_sorted(keys.deep_model()) };
            true
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{admit_key, consume};
    #[test]
    fn boundaries_and_overflow() {
        assert_eq!(consume(4, 6, 10), Some(10));
        assert_eq!(consume(4, 7, 10), None);
        assert_eq!(consume(usize::MAX, 1, usize::MAX), None);
        assert_eq!(consume(usize::MAX, 0, usize::MAX), Some(usize::MAX));
        assert_eq!(consume(1, 0, 0), None);
    }

    #[test]
    fn duplicate_keys_are_refused() {
        let mut keys: Vec<String> = Vec::new();
        for k in ["b", "a", "c", "", "a\u{0}"] {
            assert!(admit_key(&mut keys, k.to_owned()));
        }
        for k in ["a", "b", "", "a\u{0}"] {
            assert!(!admit_key(&mut keys, k.to_owned()));
        }
        assert_eq!(keys, ["", "a", "a\u{0}", "b", "c"]);
    }
}
