// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
//! The parser's value store (KYAML-ALIASES).
//!
//! One [`Store`] holds the nodes of one document in an arena. A container
//! names its children by arena index, and every child index is below its
//! parent's index, so the nodes form a directed acyclic graph read from the
//! end. An alias is a second reference to the anchored node's index; the
//! expanded tree is produced only when the document is finished.
//!
//! The store invariant states, for every node, its storage cost, container
//! height and node count as the equation over its children's figures. As
//! children always come first, induction on the index makes each cached figure
//! the exact figure of the node's fully expanded tree. Every alias copy is
//! admitted through [`Store::admit_copy`], which charges that whole cost.
use creusot_std::{invariant::Invariant, prelude::*};

/// Storage charged per node and per mapping key, on top of string bytes.
pub const OVERHEAD: usize = 64;

/// What a node holds.
pub enum Kind<L> {
    /// A scalar and the number of string bytes it stores.
    Leaf(L, usize),
    /// A sequence of children, by arena index.
    Seq(Vec<usize>),
    /// A mapping: keys in insertion order, with their values by arena index.
    Map(Vec<(String, usize)>),
}

/// One arena node and its cached figures.
pub struct Slot<L> {
    /// The node.
    pub kind: Kind<L>,
    cost: usize,
    height: usize,
    size: usize,
}

impl<L> Slot<L> {
    /// Storage cost of the expanded node: 64 per node and per key, plus
    /// string and key bytes.
    #[logic(open(self))]
    pub fn cost(self) -> Int {
        pearlite! { self.cost@ }
    }
    /// Container height: 0 for a leaf, else one more than the tallest child.
    #[logic(open(self))]
    pub fn height(self) -> Int {
        pearlite! { self.height@ }
    }
    /// Node count: 1, plus one per key, plus every child's count.
    #[logic(open(self))]
    pub fn size(self) -> Int {
        pearlite! { self.size@ }
    }
    /// Node count of the expanded node.
    #[ensures(result@ == self.size())]
    pub fn nodes(&self) -> usize {
        self.size
    }
}

/// Sum over the children `cs` of their costs in `a`.
#[logic(open)]
#[variant(cs.len())]
pub fn seq_cost<L>(a: Seq<Slot<L>>, cs: Seq<usize>) -> Int {
    pearlite! { if cs.len() == 0 { 0 } else {
        seq_cost(a, cs.pop_back()) + a[cs[cs.len() - 1]@].cost()
    } }
}
/// Sum over the children `cs` of their node counts in `a`.
#[logic(open)]
#[variant(cs.len())]
pub fn seq_size<L>(a: Seq<Slot<L>>, cs: Seq<usize>) -> Int {
    pearlite! { if cs.len() == 0 { 0 } else {
        seq_size(a, cs.pop_back()) + a[cs[cs.len() - 1]@].size()
    } }
}
/// Greatest height among the children `cs`, or 0 when there are none.
#[logic(open)]
#[variant(cs.len())]
pub fn seq_height<L>(a: Seq<Slot<L>>, cs: Seq<usize>) -> Int {
    pearlite! { if cs.len() == 0 { 0 } else {
        seq_height(a, cs.pop_back()).max(a[cs[cs.len() - 1]@].height())
    } }
}
/// Sum over the entries `es` of key bytes, key overhead and value cost.
#[logic(open)]
#[variant(es.len())]
pub fn map_cost<L>(a: Seq<Slot<L>>, es: Seq<(String, usize)>) -> Int {
    pearlite! { if es.len() == 0 { 0 } else {
        map_cost(a, es.pop_back()) + es[es.len() - 1].0@.to_bytes().len() + 64
            + a[es[es.len() - 1].1@].cost()
    } }
}
/// Sum over the entries `es` of one node per key and the value's node count.
#[logic(open)]
#[variant(es.len())]
pub fn map_size<L>(a: Seq<Slot<L>>, es: Seq<(String, usize)>) -> Int {
    pearlite! { if es.len() == 0 { 0 } else {
        map_size(a, es.pop_back()) + 1 + a[es[es.len() - 1].1@].size()
    } }
}
/// Greatest value height among the entries `es`, or 0 when there are none.
#[logic(open)]
#[variant(es.len())]
pub fn map_height<L>(a: Seq<Slot<L>>, es: Seq<(String, usize)>) -> Int {
    pearlite! { if es.len() == 0 { 0 } else {
        map_height(a, es.pop_back()).max(a[es[es.len() - 1].1@].height())
    } }
}

/// Every child index in `cs` is below `i`.
#[logic(open)]
pub fn below(cs: Seq<usize>, i: Int) -> bool {
    pearlite! { forall<k> 0 <= k && k < cs.len() ==> cs[k]@ < i }
}
/// Every value index in `es` is below `i`.
#[logic(open)]
pub fn entries_below(es: Seq<(String, usize)>, i: Int) -> bool {
    pearlite! { forall<k> 0 <= k && k < es.len() ==> es[k].1@ < i }
}

/// Node `i` of `a` points only below itself and its figures are the
/// equations over its children.
#[logic(open)]
pub fn well_formed<L>(a: Seq<Slot<L>>, i: Int) -> bool {
    pearlite! { match a[i].kind {
        Kind::Leaf(_, bytes) => a[i].cost() == 64 + bytes@ && a[i].height() == 0 && a[i].size() == 1,
        Kind::Seq(cs) => below(cs@, i) && a[i].cost() == 64 + seq_cost(a, cs@)
            && a[i].height() == 1 + seq_height(a, cs@) && a[i].size() == 1 + seq_size(a, cs@),
        Kind::Map(es) => entries_below(es@, i) && a[i].cost() == 64 + map_cost(a, es@)
            && a[i].height() == 1 + map_height(a, es@) && a[i].size() == 1 + map_size(a, es@),
    } }
}

/// Appending `x` to `a` leaves the sums over children below `a.len()` alone.
#[logic]
#[requires(below(cs, a.len()))]
#[ensures(seq_cost(a.push_back(x), cs) == seq_cost(a, cs))]
#[ensures(seq_size(a.push_back(x), cs) == seq_size(a, cs))]
#[ensures(seq_height(a.push_back(x), cs) == seq_height(a, cs))]
#[variant(cs.len())]
pub fn seq_frame<L>(a: Seq<Slot<L>>, x: Slot<L>, cs: Seq<usize>) {
    pearlite! { if cs.len() == 0 { () } else { seq_frame(a, x, cs.pop_back()) } }
}
/// Appending `x` to `a` leaves the sums over entries below `a.len()` alone.
#[logic]
#[requires(entries_below(es, a.len()))]
#[ensures(map_cost(a.push_back(x), es) == map_cost(a, es))]
#[ensures(map_size(a.push_back(x), es) == map_size(a, es))]
#[ensures(map_height(a.push_back(x), es) == map_height(a, es))]
#[variant(es.len())]
pub fn map_frame<L>(a: Seq<Slot<L>>, x: Slot<L>, es: Seq<(String, usize)>) {
    pearlite! { if es.len() == 0 { () } else { map_frame(a, x, es.pop_back()) } }
}

/// Appending `x` to `a` keeps node `j` of `a` well formed.
#[logic]
#[requires(0 <= j && j < a.len() && well_formed(a, j))]
#[ensures(well_formed(a.push_back(x), j))]
pub fn wf_frame<L>(a: Seq<Slot<L>>, x: Slot<L>, j: Int) {
    pearlite! { match a[j].kind {
        Kind::Leaf(_, _) => (),
        Kind::Seq(cs) => seq_frame(a, x, cs@),
        Kind::Map(es) => map_frame(a, x, es@),
    } }
}

/// Why [`Store::admit_copy`] refused a copy.
#[derive(Debug)]
pub enum Refusal {
    /// The copy would put a container at or below the depth limit.
    Depth,
    /// The copy's storage cost would pass the byte limit.
    Bytes,
}

/// The nodes of one document and its anchor table.
pub struct Store<L> {
    slots: Vec<Slot<L>>,
    ids: Vec<usize>,
    targets: Vec<usize>,
}

impl<L> Invariant for Store<L> {
    #[logic(open(self))]
    fn invariant(self) -> bool {
        pearlite! {
            (forall<i> 0 <= i && i < self.slots@.len() ==> well_formed(self.slots@, i))
            && self.ids@.len() == self.targets@.len()
            && (forall<i, j> 0 <= i && i < j && j < self.ids@.len() ==> self.ids[i]@ < self.ids[j]@)
            && (forall<i> 0 <= i && i < self.targets@.len() ==> self.targets[i]@ < self.slots@.len())
        }
    }
}

impl<L> Default for Store<L> {
    #[ensures(result.arena().len() == 0)]
    fn default() -> Self {
        Self::new()
    }
}

impl<L> Store<L> {
    /// The arena.
    #[logic(open(self))]
    pub fn arena(self) -> Seq<Slot<L>> {
        pearlite! { self.slots@ }
    }
    /// Anchor `id` names node `t`.
    #[logic(open(self))]
    pub fn names(self, id: usize, t: usize) -> bool {
        pearlite! { exists<k> 0 <= k && k < self.ids@.len() && self.ids[k] == id && self.targets[k] == t }
    }
    /// Anchor `id` names some node.
    #[logic(open(self))]
    pub fn defined(self, id: usize) -> bool {
        pearlite! { exists<k> 0 <= k && k < self.ids@.len() && self.ids[k] == id }
    }

    /// An empty store.
    #[ensures(result.arena().len() == 0)]
    #[ensures(forall<id: usize> !result.defined(id))]
    pub fn new() -> Self {
        Store {
            slots: Vec::new(),
            ids: Vec::new(),
            targets: Vec::new(),
        }
    }

    /// Forget every node and every anchor, as at a document boundary.
    #[ensures((^self).arena().len() == 0)]
    #[ensures(forall<id: usize> !(^self).defined(id))]
    pub fn clear(&mut self) {
        self.slots.clear();
        self.ids.clear();
        self.targets.clear();
    }

    /// Node `i`.
    #[requires(i@ < self.arena().len())]
    #[ensures(*result == self.arena()[i@])]
    pub fn slot(&self, i: usize) -> &Slot<L> {
        &self.slots[i]
    }

    /// Add a leaf storing `bytes` string bytes; its index, or `None` if a
    /// figure would overflow.
    #[ensures(match result {
        Some(i) => i@ == self.arena().len() && (^self).arena() == self.arena().push_back((^self).arena()[i@])
            && (^self).arena()[i@].cost() == 64 + bytes@,
        None => ^self == *self,
    })]
    pub fn leaf(&mut self, value: L, bytes: usize) -> Option<usize> {
        let cost = bytes.checked_add(OVERHEAD)?;
        let i = self.slots.len();
        let slot = Slot {
            kind: Kind::Leaf(value, bytes),
            cost,
            height: 0,
            size: 1,
        };
        let _a = snapshot!(self.slots@);
        self.slots.push(slot);
        proof_assert! { self.slots@ == _a.push_back(self.slots@[i@]) };
        proof_assert! { forall<j> 0 <= j && j < _a.len() ==>
        { wf_frame(*_a, self.slots@[i@], j); well_formed(self.slots@, j) } };
        Some(i)
    }

    /// Add a sequence of the nodes `children`, in order; its index, or `None`
    /// if a child is not in the arena or a figure would overflow.
    #[ensures(match result {
        Some(i) => i@ == self.arena().len() && (^self).arena().len() == i@ + 1
            && (forall<j> 0 <= j && j < i@ ==> (^self).arena()[j] == self.arena()[j]),
        None => ^self == *self,
    })]
    pub fn seq(&mut self, children: Vec<usize>) -> Option<usize> {
        let n = self.slots.len();
        let mut cost = OVERHEAD;
        let mut size: usize = 1;
        let mut height: usize = 0;
        let mut k: usize = 0;
        #[invariant(k@ <= children@.len())]
        #[invariant(below(children@.subsequence(0, k@), n@))]
        #[invariant(cost@ == 64 + seq_cost(self.slots@, children@.subsequence(0, k@)))]
        #[invariant(size@ == 1 + seq_size(self.slots@, children@.subsequence(0, k@)))]
        #[invariant(height@ == seq_height(self.slots@, children@.subsequence(0, k@)))]
        while k < children.len() {
            let c = children[k];
            if c >= n {
                return None;
            }
            let slot = &self.slots[c];
            let next_cost = cost.checked_add(slot.cost)?;
            let next_size = size.checked_add(slot.size)?;
            proof_assert! { children@.subsequence(0, k@ + 1).pop_back() == children@.subsequence(0, k@) };
            proof_assert! { children@.subsequence(0, k@ + 1)[k@] == c };
            cost = next_cost;
            size = next_size;
            if slot.height > height {
                height = slot.height;
            }
            k += 1;
        }
        proof_assert! { children@.subsequence(0, children@.len()) == children@ };
        let height = height.checked_add(1)?;
        let _a = snapshot!(self.slots@);
        self.slots.push(Slot {
            kind: Kind::Seq(children),
            cost,
            height,
            size,
        });
        proof_assert! { self.slots@ == _a.push_back(self.slots@[n@]) };
        proof_assert! { forall<j> 0 <= j && j < _a.len() ==>
        { wf_frame(*_a, self.slots@[n@], j); well_formed(self.slots@, j) } };
        proof_assert! { match self.slots@[n@].kind { Kind::Seq(cs) => {
        seq_frame(*_a, self.slots@[n@], cs@); well_formed(self.slots@, n@) }, _ => true } };
        Some(n)
    }

    /// Add a mapping of `entries`, keys in insertion order; its index, or
    /// `None` if a value is not in the arena or a figure would overflow.
    #[ensures(match result {
        Some(i) => i@ == self.arena().len() && (^self).arena().len() == i@ + 1
            && (forall<j> 0 <= j && j < i@ ==> (^self).arena()[j] == self.arena()[j]),
        None => ^self == *self,
    })]
    pub fn map(&mut self, entries: Vec<(String, usize)>) -> Option<usize> {
        let n = self.slots.len();
        let mut cost = OVERHEAD;
        let mut size: usize = 1;
        let mut height: usize = 0;
        let mut k: usize = 0;
        #[invariant(k@ <= entries@.len())]
        #[invariant(entries_below(entries@.subsequence(0, k@), n@))]
        #[invariant(cost@ == 64 + map_cost(self.slots@, entries@.subsequence(0, k@)))]
        #[invariant(size@ == 1 + map_size(self.slots@, entries@.subsequence(0, k@)))]
        #[invariant(height@ == map_height(self.slots@, entries@.subsequence(0, k@)))]
        while k < entries.len() {
            let entry = &entries[k];
            let c = entry.1;
            if c >= n {
                return None;
            }
            let slot = &self.slots[c];
            let next_cost = cost.checked_add(entry.0.len())?;
            let next_cost = next_cost.checked_add(OVERHEAD)?;
            let next_cost = next_cost.checked_add(slot.cost)?;
            let next_size = size.checked_add(1)?;
            let next_size = next_size.checked_add(slot.size)?;
            proof_assert! { entries@.subsequence(0, k@ + 1).pop_back() == entries@.subsequence(0, k@) };
            proof_assert! { entries@.subsequence(0, k@ + 1)[k@] == *entry };
            proof_assert! { entry.1 == c && c@ < n@ };
            proof_assert! { forall<j> 0 <= j && j < k@ ==>
            entries@.subsequence(0, k@ + 1)[j] == entries@.subsequence(0, k@)[j] };
            proof_assert! { entries_below(entries@.subsequence(0, k@ + 1), n@) };
            proof_assert! { map_cost(self.slots@, entries@.subsequence(0, k@ + 1))
            == map_cost(self.slots@, entries@.subsequence(0, k@))
                + entry.0@.to_bytes().len() + 64 + slot.cost() };
            proof_assert! { map_size(self.slots@, entries@.subsequence(0, k@ + 1))
            == map_size(self.slots@, entries@.subsequence(0, k@)) + 1 + slot.size() };
            proof_assert! { map_height(self.slots@, entries@.subsequence(0, k@ + 1))
            == map_height(self.slots@, entries@.subsequence(0, k@)).max(slot.height()) };
            cost = next_cost;
            size = next_size;
            if slot.height > height {
                height = slot.height;
            }
            k += 1;
        }
        proof_assert! { entries@.subsequence(0, entries@.len()) == entries@ };
        let height = height.checked_add(1)?;
        let _a = snapshot!(self.slots@);
        self.slots.push(Slot {
            kind: Kind::Map(entries),
            cost,
            height,
            size,
        });
        proof_assert! { self.slots@ == _a.push_back(self.slots@[n@]) };
        proof_assert! { forall<j> 0 <= j && j < _a.len() ==>
        { wf_frame(*_a, self.slots@[n@], j); well_formed(self.slots@, j) } };
        proof_assert! { match self.slots@[n@].kind { Kind::Map(es) => {
        map_frame(*_a, self.slots@[n@], es@); well_formed(self.slots@, n@) }, _ => true } };
        Some(n)
    }

    /// Admit a copy of node `i` placed under `depth` containers, with `used`
    /// bytes already charged against `limit`. On success, the new total
    /// charges the whole storage cost of the expanded copy, and no container
    /// of the copy sits at depth `max_depth` or deeper.
    #[requires(i@ < self.arena().len())]
    #[ensures(match result {
        Ok(total) => total@ == used@ + self.arena()[i@].cost() && total <= limit
            && depth@ + self.arena()[i@].height() <= max_depth@,
        Err(Refusal::Depth) => depth@ + self.arena()[i@].height() > max_depth@,
        Err(Refusal::Bytes) => depth@ + self.arena()[i@].height() <= max_depth@
            && used@ + self.arena()[i@].cost() > limit@,
    })]
    pub fn admit_copy(
        &self,
        i: usize,
        depth: usize,
        max_depth: usize,
        used: usize,
        limit: usize,
    ) -> Result<usize, Refusal> {
        let slot = &self.slots[i];
        if slot.height > max_depth || depth > max_depth - slot.height {
            return Err(Refusal::Depth);
        }
        match crate::consume(used, slot.cost, limit) {
            Some(total) => Ok(total),
            None => Err(Refusal::Bytes),
        }
    }

    /// Where `id` is, or where it would go, in the sorted anchor ids.
    #[ensures(match result {
        Ok(k) => k@ < self.ids@.len() && self.ids@[k@] == id,
        Err(k) => k@ <= self.ids@.len()
            && (forall<j> 0 <= j && j < k@ ==> self.ids@[j]@ < id@)
            && (forall<j> k@ <= j && j < self.ids@.len() ==> id@ < self.ids@[j]@),
    })]
    fn position(&self, id: usize) -> Result<usize, usize> {
        let mut lo: usize = 0;
        let mut hi: usize = self.ids.len();
        #[invariant(lo <= hi && hi@ <= self.ids@.len())]
        #[invariant(forall<j> 0 <= j && j < lo@ ==> self.ids@[j]@ < id@)]
        #[invariant(forall<j> hi@ <= j && j < self.ids@.len() ==> id@ < self.ids@[j]@)]
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let here = self.ids[mid];
            if here == id {
                return Ok(mid);
            } else if here < id {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        Err(lo)
    }

    /// Let anchor `id` name node `i`.
    #[requires(i@ < self.arena().len())]
    #[ensures((^self).names(id, i) && (^self).arena() == self.arena())]
    pub fn anchor(&mut self, id: usize, i: usize) {
        match self.position(id) {
            Ok(k) => {
                self.targets[k] = i;
                proof_assert! { self.ids@[k@] == id && self.targets@[k@] == i };
            }
            Err(k) => {
                let _ids = snapshot!(self.ids@);
                let _targets = snapshot!(self.targets@);
                self.ids.insert(k, id);
                self.targets.insert(k, i);
                proof_assert! { forall<j> 0 <= j && j < k@ ==> self.ids@[j] == _ids[j] };
                proof_assert! { forall<j> k@ < j && j <= _ids.len() ==> self.ids@[j] == _ids[j - 1] };
                proof_assert! { forall<j> 0 <= j && j < k@ ==> self.targets@[j] == _targets[j] };
                proof_assert! { forall<j> k@ < j && j <= _targets.len() ==> self.targets@[j] == _targets[j - 1] };
                proof_assert! { self.ids@[k@] == id && self.targets@[k@] == i };
            }
        }
    }

    /// The node anchor `id` names, if any.
    #[ensures(match result {
        Some(t) => self.names(id, t) && t@ < self.arena().len(),
        None => !self.defined(id),
    })]
    pub fn lookup(&self, id: usize) -> Option<usize> {
        match self.position(id) {
            Ok(k) => Some(self.targets[k]),
            Err(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Refusal, Store};

    #[test]
    fn figures_copies_and_document_reset() {
        let mut store = Store::new();
        let a = store.leaf((), 3).unwrap();
        let b = store.leaf((), 0).unwrap();
        let seq = store.seq(vec![a, b, a]).unwrap();
        let map = store.map(vec![("k".to_owned(), seq)]).unwrap();
        // 64 + (64 + 1 + (64 + 67 + 64 + 67)) and 1 + (1 + 4) nodes.
        assert_eq!(store.slot(map).nodes(), 6);
        assert_eq!(store.admit_copy(map, 0, 2, 0, usize::MAX).unwrap(), 391);
        assert!(matches!(
            store.admit_copy(map, 1, 2, 0, usize::MAX),
            Err(Refusal::Depth)
        ));
        assert!(matches!(
            store.admit_copy(map, 0, 2, 0, 390),
            Err(Refusal::Bytes)
        ));
        assert!(store.seq(vec![99]).is_none());
        store.anchor(7, seq);
        assert_eq!(store.lookup(7), Some(seq));
        store.clear();
        assert_eq!(store.lookup(7), None);
    }
}
