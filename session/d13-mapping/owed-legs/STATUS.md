# D13 owed proofs: status for pickup

Ruling (owner, 30 December 2026): PR #75, "20 theorems now". The move itself is mathesis #185. These files are the recheck proofs that move leaves owed. They wait here because the session that wrote them could not push to mathesis.

## Done

| File | Goes to (mathesis) | Covers | mathesis gate, on #185 at `e62b9b1` |
|---|---|---|---|
| `CodecCanon.lean` | `verification/proofs/lean4/` | THY-2 to THY-7 in Lean, 20 of 20 | PASS: no axioms, 77 theorems and 63 definitions |
| `CodecSpineOwed.v` | `verification/proofs/coq/`, after `CodecSpine.v` | THY-4 and THY-7 in Rocq, the 9 names `CodecSpine.v` lacks | PASS: 15 declarations closed; `coqchk` finds no assumption |

Checked with Lean 4.29.0 (the pinned release) and Rocq 8.18.0 (a nixpkgs build, not the Guix one).

## Not done

- No receipt row, no grade. A stand-alone check is not a receipt.
- The statement comparisons (§2.2) are not signed. Until a signer outside the drafting lineage (R7) signs them, these legs count toward no grade. The author of these files must not sign.

## Next step

1. Copy both files into mathesis with these MANIFEST lines, then `git add` them (the gate refuses untracked files):
   - `verification/proofs/lean4|CodecCanon.lean|gated| theory shelf (D13): Lean leg of THY-2 to THY-7, re-proved, 20 of 20; core only; no axiom`
   - `verification/proofs/coq|CodecSpineOwed.v|gated| theory shelf (D13): Rocq leg of the 9 names CodecSpine.v leaves owed (THY-4, THY-7), re-proved; imports CodecSpine (listed above, compiled first); Print Assumptions: closed; coqchk -o: no assumption`
2. Best done as part of M1 or before M2. Later, each file makes the Rocq and Lean receipts stale once more.
3. In M2, all six claims can then be recorded `re-proved` in both provers, as `BRIDGE-PENDING` until signed.

## For the signer

`CodecCanon.lean` lists its correspondence choices at the top. One matters: Agda's `_~_` is a recursive function and Lean's `Sim` is an inductive relation. The lemmas `sim_*_iff`, `simL_cons_iff`, `allin_cons_iff`, `match_cons_iff` and `sim_tag` prove Agda's clauses of it, so that difference is checked by Lean.
