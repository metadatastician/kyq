# D13 owed proofs: status for pickup

Updated 30 December 2026. Ruling (owner): PR #75, "20 theorems now". The move itself is mathesis #185, done by another session. This folder holds the recheck proofs that were owed, for both repositories.

**In short:** all 93 theorems of the kyq spine now have a Rocq and a Lean proof that check, with no axioms. None of this is a receipt or a grade yet.

## Done

| Group | Rocq | Lean |
|---|---|---|
| 20 that move to mathesis (rows 1-20, THY-2 to THY-7) | 11 already in mathesis #185, 9 in `CodecSpineOwed.v` | 20 in `CodecCanon.lean` |
| 38 generic ones that stay in kyq (rows 33-70) | 4 already in `KyqSpine.v`, 34 in `KyqCodecOwed.v` | 17 in `KyqCodec.lean`, 21 in `KyqModel.lean` |
| 35 profile ones that stay in kyq (rows 21-32, 71-93) | 12 in `KyqMeasureOwed.v`, 23 in `KyqProfileOwed.v` | 12 in `KyqMeasure.lean`, 23 in `KyqProfile.lean` |

`KyqKernel.v` is `CodecSpineOwed.v` with its import changed to `KyqSpine`, so that the kyq files build today. Once kyq imports the moved files, drop it and use mathesis's.

What was checked:

- **For mathesis:** both files pass its own Lean and Rocq gates, on top of #185 at `e62b9b1`.
- **For kyq, Rocq:** every theorem and lemma is "Closed under the global context"; `coqchk -o` finds no assumption.
- **For kyq, Lean:** an audit of every constant finds axioms (`propext`) only in 13 `injEq` lemmas that Lean generates itself. No theorem uses them. The audit was seen to catch a planted axiom.
- Versions: Lean 4.29.0 (the pinned release) and Rocq 8.18.0 (a nixpkgs build, not the Guix one).

## Not done

- No receipt row and no grade, in either repository.
- The statement comparisons (§2.2) are not signed. Until a signer outside the drafting lineage (ruling R7) signs them, these legs count toward no grade. The session that wrote these files must not sign.
- The kyq files are not wired into `run-proofs.sh`. Its Lean leg still reports OPEN.

## Next steps

1. **mathesis**, best before M2, since each file makes the receipts stale once more. Copy `CodecCanon.lean` and `CodecSpineOwed.v` in, add these MANIFEST lines, and `git add` the files (the gate refuses untracked ones):
   - `verification/proofs/lean4|CodecCanon.lean|gated| theory shelf (D13): Lean leg of THY-2 to THY-7, re-proved, 20 of 20; core only; no axiom`
   - `verification/proofs/coq|CodecSpineOwed.v|gated| theory shelf (D13): Rocq leg of the 9 names CodecSpine.v leaves owed (THY-4, THY-7), re-proved; imports CodecSpine (listed above, compiled first); Print Assumptions: closed; coqchk -o: no assumption`
2. **kyq**, after the move (K1b), so the files are wired once: add the Rocq files to `rocq_sources`, write the Lean leg of `run-proofs.sh`, and record runs.
3. **Signing**, by a session outside this lineage. Then the reader can derive higher grades.

## For the signer

Each file states its correspondence choices at the top. These differ from Agda in style and need the closest look:

- **Equality up to member order.** Agda's `_~_` is a recursive function; Lean's `Sim` is inductive. The lemmas `sim_*_iff`, `simL_cons_iff`, `allin_cons_iff`, `match_cons_iff` and `sim_tag` prove Agda's clauses of it.
- **`AllNum`** (every number leaf satisfies P) is inductive in Rocq and recursive in Agda and Lean.
- **Row 13 and row 59 in Rocq** keep the shapes already recorded for `KyqSpine.v`. The Lean versions follow Agda.

## To check again

With Lean 4.29.0 on the path, in a copy of this folder:

    for f in CodecCanon KyqCodec KyqModel KyqMeasure KyqProfile; do LEAN_PATH=. lean -o $f.olean $f.lean; done
    bash audit-lean.sh

With Rocq 8.18.0, in a copy of this folder that also holds `verification/proofs/rocq/KyqSpine.v`:

    for f in KyqSpine KyqKernel KyqCodecOwed KyqMeasureOwed KyqProfileOwed; do coqc -R . KyqProofs $f.v; done
    coqchk -o -silent -R . KyqProofs KyqProofs.KyqProfileOwed    # about 45 seconds
