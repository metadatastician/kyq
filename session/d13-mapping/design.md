# D13 move design (label: design)

**Corrected 2026-12-28** after the two critiques in [`critiques.md`](critiques.md), which ran the design in scratch copies. A tag such as (C1) points to a finding there. Nothing has been moved.

**Inputs.** All repositories were read-only, and I edited, committed and pushed nothing in any of them.
- kyq at `6ab1249` (`6ab124976c190b30b1154f0fcadfe1053a2465d9`)
- mathesis at `857b8b5`
- a private sibling repository, not named here because this repository is public
- standards at `d11542d` (the public clone in scratch)
- the three maps (`shelf.md`, `split.md`, `receipts.md`)
- for the corrections: mathesis at `4c3076c` (2026-12-28). `file:line` references to mathesis below are still those of `857b8b5`.

**What I checked.** Every fact below I read in a file, apart from three things I computed with git or sha256sum:
- the kyq receipt digest `f07d4e4f9419e2f87ecad817a88dd6863f75055aab390130d49ff85acc8aff00`;
- the full commits `a06ff204b31705cec1e87237f7d9a7a716d84674` and `a33f2fe420c8a85d4f1f2c7aa443ccf3e36db9f5`;
- `KyqSpine.v` sha256 `7f5423700dd53702d68043f525a9f8476b2e530f0507d292c342dbe09e843659`.

`git diff a06ff204 6ab1249 -- verification/proofs/agda verification/proofs/rocq` touches only `agda/README.adoc`, so no `.agda` or `.v` source has changed since the signed revisions.

**Run since, in scratch copies only.** `critiques.md` lists each check: Agda 2.7.0.1 and Rocq 8.18.0 (nixpkgs builds, not the Guix pin), mathesis's own gates, the receipt generator and the pinned reader. The run rows were stand-ins, so the grades below are what the tools derive once real runs exist. Lean, the Guix shell, CI, `run-proofs.sh` after the K1b changes, the parity guard and the theory ledger were not run.

**Labels.** Where a choice exists, *[elegant arm]* marks the default under doctrine 15. *[departure]* marks a place where I recommend something else, with the reason.

---

## 0. Preconditions found by the maps (they shape the sequence)

1. **mathesis `main` was red; the repair has landed.**
   - At `857b8b5` the receipt check failed. mathesis #177 wrote the Rocq and Lean legs as stale, and #176 fixed the step that lists a run's ledger rows.
   - At `4c3076c`, `grade-receipt.sh --check` passes: all five claims derive PWG-3 (C5).
   - Still open there: recording the rows of a green main run, which is step 2 of #176. D13 does not depend on it, because M2 records a later run.
2. **One input set per prover covers every claim.** `receipt_inputs agda` is the union of the cones of `AGDA_ROOTS`, and Rocq takes every gated `.v` (`grade-receipt.sh:127-137`).
   - Adding `CodecSpine.v` makes the Rocq leg of THY-1 and APP-1..4 stale (it already is).
   - Changing `AGDA_ROOTS` makes the Agda leg stale too, and a claim with no current Agda leg is **ungraded**, not PWG-3. Three registry tests then fail, `just check` is red, and `main` emits no ledger rows. So `AGDA_ROOTS` changes in M2, together with the recorded run, and not in M1 (C2).
   - The registry does not drop, because the pins stay at `10f9f46` until M3. With that order the receipt at HEAD stays at PWG-3 for those 5 claims until M2.
   - Every PR that causes this says so in its description. Nothing drops silently.
3. **mathesis's legs-record hook refuses a Rocq-only claim.**
   - The hook needs two `correspondence `RECONCILED`` rows or the Rocq-and-Lean sentence (`grade-receipt.sh:163-168`).
   - The generator counts any claim with one RECONCILED leg (standards@b8b20d6 `scripts/proof-receipt.sh:929-939`).
   - So the hook must change before any D13 claim can be graded.
4. **The private sibling repository cannot be a dependant.**
   - It is private and absent from `docs/atlas/census/repos.jsonl`, so `scripts/registry/theory.mjs:48` refuses it. It depends on none of the spine today.
   - A mathesis record must not name a private repository (`claims-registry.mjs:140-141`). So this design names it nowhere, and it needs no PR.
5. **"Superseded with a reason" cannot express a move.**
   - `superseded` is a run-receipt state inside one home ledger (PROOF-POLICY:822-831; `proof-receipt.sh:494-555`).
   - The wording at kyq `D13-THEORY-SPLIT.adoc:199-203` and `docs/status/PROOF-STATUS.adoc:35-37` overclaims, and K0 corrects it.
6. **D19 bars the drafting session `01J4QvDfz1YU7QHUKxFJhUN6`** (kyq `scripts/grade-receipt.sh:83`), which also wrote this design, and any agent under it. The session that corrected the design should not sign either.

---

## 1. Module sets

### 1.1 Generic set, to mathesis (7 Agda + 1 Rocq), moved byte-faithful under a rename map *[elegant arm]*

**Rules.**
- One file in kyq becomes one file in mathesis.
- No file splits, and no edits to statements or comments beyond the whole-word module rename.
- The Rocq file is identical except that its last 15 lines, the `Print Assumptions` commands, are dropped (C1).

**Why.** The §2.2 records (kyq PROOF-STATUS:290-431) pin files, lines and a sha256. A pure rename keeps every Agda line number, because only the `module` and `open import` lines change and their line count does not. The Rocq statements and proofs, lines 1 to 507, keep their bytes and line numbers. A machine witness then shows that nothing else changed (§5.3).

**What is deferred.** The split map's finer cut (`KyqCodec` into TV and Crossing modules, `ValueEq` to the generic side, prelude trimming: split.md §3-4) changes bytes. It is deferred to a later, optional cleanup PR.

**Why the 15 lines go (C1).** mathesis's gate appends its own `Print Assumptions` for every declaration and counts the "Closed under the global context" lines. The file's own 15 commands make that 62 against 47, so the unchanged file fails the gate. Without them it passes, and the gate still prints the same 15 reports. The other way, changing how the gate counts, edits a proof gate for one file.

**Departure, and why.** Splitting now would be the more modular end state. But it forces a full re-comparison of the 15 Rocq statements instead of a witness check, and a module split is a structure change that can be done later without touching any statement.

| kyq file (at `a06ff204…`) | mathesis file | Agda module | Lines | Transform |
|---|---|---|---|---|
| `verification/proofs/agda/KyqPrelude.agda` | `verification/proofs/agda/CodecPrelude.agda` | `CodecPrelude` | 190 | rename map |
| `…/KyqOrder.agda` | `…/CodecOrder.agda` | `CodecOrder` | 173 | rename map |
| `…/KyqValue.agda` | `…/CodecValue.agda` | `CodecValue (Num : Set)` | 223 | rename map |
| `…/KyqUnique.agda` | `…/CodecUnique.agda` | `CodecUnique (Num : Set)` | 150 | rename map |
| `…/KyqRecursive.agda` | `…/CodecRecursive.agda` | `CodecRecursive (Num : Set)` | 411 | rename map |
| `…/KyqCodec.agda` | `…/CodecLaws.agda` | `CodecLaws` | 370 | rename map |
| `…/KyqModel.agda` | `…/CodecModel.agda` | `CodecModel (Num : Set)` | 277 | rename map |
| `verification/proofs/rocq/KyqSpine.v` (at `a33f2fe…`) | `verification/proofs/coq/CodecSpine.v` | Rocq library `CodecSpine` | 507 (was 522) | drop lines 508-522; sha256 becomes `8e0531ddd4815f05f7158dd316aba858f1687a8deaac1f0ae8a25f98cd638afc` |

**Rename map.** The file `verification/proofs/provenance/d13-rename.sed` holds exactly 7 lines, GNU sed, whole word:

```
s/\bKyqPrelude\b/CodecPrelude/g
s/\bKyqOrder\b/CodecOrder/g
s/\bKyqValue\b/CodecValue/g
s/\bKyqUnique\b/CodecUnique/g
s/\bKyqRecursive\b/CodecRecursive/g
s/\bKyqCodec\b/CodecLaws/g
s/\bKyqModel\b/CodecModel/g
```

**What the map does not touch.**
- `KyqMeasure` and `KyqProfile` are not in the map. Their mentions in comments (`KyqValue.agda:18`, `KyqModel.agda:8`) stay, because they name modules that stay in kyq.
- `CodecSpine.v` keeps its comments, which name `KyqOrder`, `KyqValue` and the other old modules. They are pointers to history; a comment cleanup is a later PR.
- SPDX lines are not touched. Licence edits are owner-manual, and the map never matches them.
- Comments that use kyq vocabulary ("kyq JCS-1" at `KyqUnique.agda:12`, JCS-5(a), R3 at `KyqCodec.agda:155`, the KYAML header gap at `KyqCodec.agda:26-32`) also stay. Condition 1 of the admission rule tests statements, not comments.

**Flags.**
- Every file already carries `{-# OPTIONS --safe --without-K --cubical-compatible #-}`, which is mathesis's convention (`check-proofs.sh:85`).
- **Do not add `--no-libraries`** to mathesis's gate. The seven files pass without it, the cone holds no library module, and adding it edits a gate script for no gain. Field (c) of the restated records then says `--safe --without-K --cubical-compatible`, with a note that kyq's run also passed `--no-libraries` (C6).
- Rocq: `coqc CodecSpine.v` from `verification/proofs/coq`. It imports only the stdlib (`KyqSpine.v:20`: List, Bool, Arith, Lia, Permutation) and no `KyqProofs` path, so it compiles without `-R`.

**MANIFEST lines** (format `check-proofs.sh:33-45`):
- `verification/proofs/agda/MANIFEST` gets 7 lines, `verification/proofs/agda|CodecPrelude.agda|gated| theory shelf (D13): generic codec spine, moved from metadatastician/kyq a06ff204 under provenance/d13-rename.sed; binds BUILTIN EQUALITY and NATURAL itself, no Agda.Builtin import`, and likewise for the other six.
- `verification/proofs/coq/MANIFEST` gets 1 line after the Token lines: `verification/proofs/coq|CodecSpine.v|gated| theory shelf (D13): Rocq leg of THY-2, THY-3, THY-5, THY-6, THY-8, THY-10, re-proved; lines 1-507 of metadatastician/kyq a33f2fe verification/proofs/rocq/KyqSpine.v; stdlib only; Print Assumptions: closed; coqchk -o: no assumption`.
- No Lean file. The Lean MANIFEST is unchanged, so the Lean input set is unchanged by this move.

**`AGDA_ROOTS`** (`grade-receipt.sh:59`), **in M2, not M1** (C2): add `"$AGDA/CodecModel.agda"`. Its cone is all 7 modules: Model imports Order, Value, Laws and Recursive, and Recursive imports Unique (`KyqModel.agda:32-36`, `KyqRecursive.agda:24-27`).

**Trusted base.** `CodecPrelude` binds its own builtins and imports no `Agda.Builtin` (`KyqPrelude.agda:4-15,70`, per the shelf map), so the cone reaches only `Agda.Primitive`, and the six-entry `receipt_trusted_base` (`grade-receipt.sh:103-111`) is unchanged. Confirmed: the gate reports the cone as `Agda.Primitive` and the seven Codec modules.

**Hazard.** No mathesis module may import both `CodecPrelude` and `Agda.Builtin.Nat` or `Agda.Builtin.Equality` (for example via `TokenLattice`), because the BUILTIN bindings would clash. Record this in the MANIFEST note above.

**Negative controls move with their theorems.**

| kyq control | mathesis path | Must fail with (kyq `run-proofs.sh:148-160`) |
|---|---|---|
| `agda/controls/CanonRespNoWF.agda` | `tests/proofs/controls/agda/CanonRespNoWF.agda` | `⊤ !=< (WF v)` |
| `agda/controls/IsortUniqueNoDistinct.agda` | `tests/proofs/controls/agda/IsortUniqueNoDistinct.agda` | `⊤ !=< (DistinctKeys xs)` |
| `agda/controls/MalleableCheck.agda` | `tests/proofs/controls/agda/MalleableCheck.agda` | `b != canon b of type Value` |
| `agda/controls/TvSoundValidity.agda` | `tests/proofs/controls/agda/TvSoundValidity.agda` | `(InDom o → check o ≡ true) should be a` |
| `agda/controls/UnsortedIsNF.agda` | `tests/proofs/controls/agda/UnsortedIsNF.agda` | `false != true of type Bool` |
| `rocq/controls/UnsortedIsFixed.v` | `tests/proofs/controls/coq/UnsortedIsFixed.v` | `Unable to unify` |
| `rocq/controls/OneArgCanonOfInput.v` | `tests/proofs/controls/coq/OneArgCanonOfInput.v` | `Unable to unify "canon nat i" with "VNull nat"` |

- The Agda controls take the same sed map.
- The Rocq controls take one extra map line: `s/^From KyqProofs Require Import KyqSpine\.$/Require Import CodecSpine./`.
- The controls sit outside `verification/proofs/`, so the MANIFEST coverage check (`check-proofs.sh:388-408`) does not see them.
- New runner `tests/proofs/spine_controls_test.sh agda|coq`. It ports `run_controls` (kyq `run-proofs.sh:161-176`): each control must exit non-zero, and its output must contain the expected string.
  - Agda: `agda --safe --without-K --cubical-compatible --no-libraries -i verification/proofs/agda -i tests/proofs/controls/agda F`.
  - Rocq: `coqc -Q verification/proofs/coq "" F`.
- Call it from `tests/proofs/gate_controls_test.sh`, which each lane already runs, so no workflow file changes (C6).
- Confirmed: all 7 moved controls are refused with exactly the strings above.

### 1.2 Residual kyq set (stays home; imports the generic set at a pinned mathesis commit)

- `verification/proofs/agda/KyqMeasure.agda`: rows 21-32, whole file, no split. Its imports (`:35-37`) are renamed to `CodecPrelude`, `CodecOrder` and `CodecValue Num`.
- `verification/proofs/agda/KyqProfile.agda`: rows 71-93. Its imports (`:38-41`) are renamed to `CodecPrelude`, `CodecOrder`, `CodecLaws` and `CodecValue`. `ValueEq` (`:171-297`) stays in place in this move.
- `verification/proofs/agda/All.agda`: imports `KyqMeasure` and `KyqProfile`. The cone pulls the Codec modules through `-i`.
- `sed -E -f d13-rename.sed` on both files does this. In `KyqProfile` it also changes qualified names, 16 lines in all. Confirmed: `All`, `KyqMeasure` and `KyqProfile` check against the moved modules; the cone is those three, `Agda.Primitive`, and four of the seven Codec modules.
- Controls stay in kyq: `KInForce`, `LargeFloatClosed`, `PlantedPostulate`, `PlantedTerminating`, and `controls/runner/{KyqStray,LexDecoys,LexHidden}.agda`, plus `rocq/controls/runner/Stray.v`, which stays for a future Rocq leg.
- **Five of those files import `KyqPrelude`** (`KInForce`, `LargeFloatClosed`, `PlantedPostulate`, `PlantedTerminating`, `runner/KyqStray`) and take the same sed map in K1b. Without it three of them fail for the wrong reason, "Failed to find source of module KyqPrelude" (C4). With it all four theorem-level controls are refused with their expected strings.
- **No Rocq source stays in kyq.** All 15 Rocq theorems are generic (`D13-THEORY-SPLIT.adoc:69-70`).
- No kyq `KyqPrelude` remains. The profile-only prelude items (`if_then_else_` at `:60`, the `+` and `max` laws at `:117-170`, `_≤ᵇ_` at `:172-176`) are generic facts about ℕ and travel inside `CodecPrelude`. That is sound, and it avoids a second BUILTIN-binding prelude in kyq's cone, which would clash.

---

## 2. Theorem lists: 12 claims, homogeneous in their legs *[elegant arm]*

**Rule.** A claim is the statement a dependant relies on. Its supporting lemmas, witnesses and countermodels are further names inside the claim. APP-4, which lists 9 names (`docs/atlas/claims/claims.jsonl:22`), is the precedent.

**Constraint.** No claim mixes a Rocq-covered name with an uncovered one. So each claim's derived grade equals the grade kyq derived for every one of its names, and nothing drops.

**Pin constraint.** Each claim lies in one Agda module, because a pin has one `agda.module` (`claims-registry.mjs:158-161`).

**Name qualification.** Names are written as Agda resolves them. Confirmed: a scratch module that uses all 58 qualified names type-checks, and the 58 plus the residual 35 are kyq's 93. I read the qualification from the indentation in `KyqCodec.agda`: `Laws` starts at `:73`, `RefCheck` at `:157` (4-space body), `CrossingLaws` at `:239`, `LossLaws` at `:290` and `Compose` at `:325`.

| Claim | Module | Agda names (kyq row) | Rocq leg | Lean | Derived PWG expected | Dependant family |
|---|---|---|---|---|---|---|
| THY-2 | `CodecOrder` | `leq-total` (1), `leq-antisym` (2), `leq-trans` (3) | re-proved, `CodecSpine.v:38,49,…` | unavailable | PWG-2i | A |
| THY-3 | `CodecValue` | `canon-nf` (4), `nf-fixed` (5), `canon-idem` (6) | re-proved | unavailable | PWG-2i | A |
| THY-4 | `CodecValue` | `nf-covered` (7), `image-nf` (8), `isort-perm` (9), `canon-not-id` (10) | unavailable | unavailable | PWG-3 | A |
| THY-5 | `CodecUnique` | `sorted-unique` (11), `isort-unique` (12), `no-unique-without-distinct` (13) | re-proved | unavailable | PWG-2i | A |
| THY-6 | `CodecRecursive` | `canon-resp` (14), `nf-unique` (16) | re-proved | unavailable | PWG-2i | A |
| THY-7 | `CodecRecursive` | `canon-resp-needs-wf` (15), `canon-wf` (17), `~-canon` (18), `ker-sound` (19), `ker-canon` (20) | unavailable | unavailable | PWG-3 | A |
| THY-8 | `CodecLaws` | `Laws.tv-sound` (33), `Laws.tv-complete` (34), `Laws.tv-iff` (35) | re-proved | unavailable | PWG-2i | B |
| THY-9 | `CodecLaws` | `Laws.closure` (36), `Laws.c-resp` (37), `Laws.roundtrip≈` (38), `Laws.canonical-gate-valid` (39), `Laws.RefCheck.ref-nonmalleable` (40), `Laws.RefCheck.ref-complete` (41), `Laws.RefCheck.gate-closure` (42) | unavailable | unavailable | PWG-3 | B |
| THY-10 | `CodecModel` | `one-arg-not-tv` (59) | re-proved | unavailable | PWG-2i | B |
| THY-11 | `CodecModel` | `model-normidem` (50), `model-roundtrip` (51), `model-nonmalleable` (52), `model-complete` (53), `model-tv` (54), `loose-validity` (55), `loose-not-nonmalleable` (56), `validity-not-tv-sound` (58) | unavailable | unavailable | PWG-3 | B |
| THY-12 | `CodecLaws` | `CrossingLaws.free-≈-trivial` (43), `LossLaws.roundtrip-upto` (44), `LossLaws.upto-lossless` (45), `CrossingLaws.sem-roundtrip` (46), `Compose.roundtrip-compose` (47), `Compose.covered-compose` (48), `Compose.faithful-compose` (49) | unavailable | unavailable | PWG-3 | C |
| THY-13 | `CodecModel` | `covered-not-enough` (57), `model-separates` (60), `coarse-gate` (61), `coarse-rt` (62), `coarse-idem` (63), `coarse-norm-faithful` (64), `coarse-not-separating` (65), `drop-not-faithful` (66), `wrap-roundtrip` (67), `wrap-covered-image` (68), `wrap-not-covered` (69), `covered-vacuous` (70) | unavailable | unavailable | PWG-3 | C |

**Census.**
- Generic, moved: 58 of 93 Agda names, in 12 claims.
  - Expected PWG-2i: 6 of 12 claims (15 of 58 names).
  - Expected PWG-3: 6 of 12 claims (43 of 58 names).
  - Ungraded: 0 of 12.
- By family: A has 20 of 58 names in 6 claims; B has 19 of 58 in 4; C has 19 of 58 in 2.
- Residual in kyq: 35 of 93, all expected PWG-3 (35 of 35), as today. kyq's 78 PWG-3 are these 43 + 35.
- The mathesis theory shelf after M3: 13 claims, THY-1 to THY-13.
- Lean covers 0 of 58 names. Rocq covers 15 of 58.

**Claim-pin statements** (the `statement` field must name no repository's type or wire format; condition 1). Six of the twelve claimed more than their theorems prove (THY-5, 8, 9, 10, 12 and 13) and are corrected; THY-4, 6 and 7 are made more exact (C7):
- THY-2: "The RFC 8785 member order, lexicographic on code units, is total, antisymmetric and transitive."
- THY-3: "Canonicalisation lands in normal form, fixes normal forms and is idempotent."
- THY-4: "The normal forms are exactly the image of canonicalisation, whose sorting step only permutes members; canonicalisation is not the identity."
- THY-5: "At one object level, two lists with distinct member names and the same members sort to the same list; without distinct names this can fail."
- THY-6: "On well-formed values, canonicalisation respects order-insensitive equality, and two normal forms that are equal in that sense are identical."
- THY-7: "On well-formed values the kernel of canonicalisation is exactly order-insensitive equality; without well-formedness, values equal in that sense can canonicalise differently."
- THY-8: "For any format whose norm is idempotent and whose codec round-trips, and any output check that is non-malleable and complete, two-argument validation accepts (in, out) exactly when in is in the domain and out = c (p in)."
- THY-9: "Codec laws: c is ≈-invariant; if the norm is idempotent and the codec round-trips, the round trip holds modulo ≈; if the domain is also closed under norm, the accept set is closed and the reference check, given sound and complete tests for the domain and for equal texts, is non-malleable and complete."
- THY-10: "An output that is in normal form need not be the canonical form of the given input, so the normal-form check alone is not translation validation."
- THY-11: "The TV hypotheses are jointly satisfiable, and validity alone gives neither non-malleability nor TV soundness."
- THY-12: "A crossing that round-trips up to ≈ round-trips up to any declared coarser quotient, and exactly so when the quotient adds nothing; round trip, coverage and faithfulness compose when the domains and images of the two crossings chain and their maps respect ≈."
- THY-13: "Countermodels: round trip with coverage does not give non-malleability; under a constant norm a converter that drops everything is faithful; under a separating norm it is not; coverage depends on the chosen image."

The table row and pin of each claim pass mathesis's own `validate`, and 13 admissions (THY-1 and these 12, placeholder texts) pass `validateAdmissions`; an unlisted dependant is refused.

---

## 3. Admission records: one per claim, 12 records (the shelf rule)

**The rule.** The README asks for "one authored admission record for each theorem" (`docs/theory/README.adoc:35-37`). The gate enforces one admission per theory-shelf pin (`theory.mjs:39-40,51`). A claim is the pinned theorem, so there are 12 records. Fields are closed: `admitted, dependant{path, repository, rule}, id, owner, theory`, in JCS key order (`theory.mjs:18-19`; JCS form checked by `just ijson-check`).

**Condition-3 dependants.** All of them are real, public and listed. Each is related to its claim **by statement**: the rule presupposes the property and does not cite the theorem. Every record says so.

**A. Canonical form** (THY-2 to THY-7)
- `{"path":"3-practice/JSON-POLICY.adoc","repository":"metadatastician/standards","rule":"Rule J-1 (owner ruling D306): every JSON file the estate authors is an I-JSON message with no duplicate member names, serialised by JCS (RFC 8785) with members sorted by UTF-16 code unit. The rule presupposes this theorem by statement; it does not cite it."}`
- Source: standards@d11542d `3-practice/JSON-POLICY.adoc:37-49`. `metadatastician/standards` is public (`repos.jsonl:437`).
- THY-5's rule text should quote J-1 item 1, "no duplicate member names". THY-7's should state that WF is the distinct-names condition at every depth.

**B. Two-argument TV** (THY-8 to THY-11)
- `{"path":"conformance/tv/tv.js","repository":"metadatastician/kyq","rule":"kyq's translation-validation oracle states tv(in, out) = OK iff in ∈ Dom and out = c(p in) (line 18) and runs on every push and PR (.github/workflows/conformance.yml:56). It is unverified test evidence; the dependence is by statement."}`
- Source: kyq `conformance/tv/tv.js:4-5,18`; `.github/workflows/conformance.yml:56`. `metadatastician/kyq` is public (`repos.jsonl:422`).
- Conditional: this is a real dependant only if a kyq interface counts under condition 3 (owner question Q3).

**C. Faithful≈** (THY-12 and THY-13)
- `{"path":"1-formats/deed/mappings/README.adoc","repository":"metadatastician/standards","rule":"Every mapping spec carries a field table (anything not in the table does not translate) and a drop doctrine (what is deliberately not carried over). Faithful≈ up to declared losses, and its composition along A2ML → translator → deed, is the property the rule presupposes, by statement."}`
- Source: standards@d11542d `1-formats/deed/mappings/README.adoc:16-23`.
- This replaces the private dependant that kyq's `D13-THEORY-SPLIT.adoc` gives for this family, which cannot be named (§0.4) and is not yet a dependency.

**Lemmas, witnesses and countermodels.** THY-4, THY-7, THY-9, THY-11 and THY-13 are not standalone claims with invented dependants. Each record's `rule` text says which statement they support:
- THY-4 and THY-7 carry the canonical-form statement of THY-3 and THY-6;
- THY-11 makes THY-8 and THY-9's hypotheses non-vacuous;
- THY-13 shows why THY-12 needs norm separation.

**`theory` field.** Example for THY-2: "It names no type, function or wire format of one repository: it holds for any implementation of the RFC 8785 member order (PROOF-POLICY §1)."

**`owner` field.** Example for THY-2: "No single system owns it: RFC 8785 is an external standard, and kyq and ijson-jcs are two implementations of it." For B and C: "…holds for any format and codec meeting the abstract Format laws; no system's code is named."

**`admitted`** is the M3 merge date.

**Non-vacuity caveat** (split map §3.8). `CodecModel` is a degenerate witness: a total parser with `Dom = ⊤` (`KyqModel.agda:7-8,112-115`). The witness where refusal matters, `toy-gate`, stays in kyq. Record this in THY-11's PROOF-STATUS section. Option A of the split map (a generic witness with `Dom = WF`) is a later proof task (§8), not a precondition.

---

## 4. Import mechanism: fetch at pin through `receipt_imports` *[elegant arm, recommended; no departure]*

This is the §8.5.1 "Imported repositories" route (PROOF-POLICY:1001-1024, owner ruling 2026-11-14), with generator hooks `receipt_imports` and `receipt_ensure_import` (`proof-receipt.sh:148-153`) and checker `check-proof-receipt.sh --import` (receipts.md Q3). The alternatives were vendoring, a submodule and Guix:
- vendoring puts the binding outside the proof receipt;
- a submodule is not hashable as a home input, and VENDORING.adoc:143 rejects it;
- Guix is additive only and gains no grade.

kyq changes (K1b):
1. **New file `verification/proofs/mathesis.pin`**, one line: `hyperpolymath/mathesis <40-hex M3 squash commit on mathesis main>`.
2. **`scripts/grade-receipt.sh`:**
   - `receipt_ensure_import R C D` runs `git init -q D && git -C D fetch --depth 1 https://github.com/$R $C && git -C D checkout -q FETCH_HEAD`, then checks that `git -C D rev-parse HEAD` equals `C`. It follows the same pattern as kyq's standards fetch (`grade-receipt.sh:26-46`).
   - `receipt_imports agda C` prints `hyperpolymath/mathesis|<pin>|target/receipt-imports/<pin>|verification/proofs/agda/<M>.agda` for each Codec module in the cone. Derive the list from the `--dependency-graph` cone of `All.agda`, filtered to the include directory; do not hard-code it.
   - `receipt_inputs agda` adds `verification/proofs/mathesis.pin`, because a repin must change the home `:inputs-sha256` (PROOF-POLICY:1023-1024).
3. **`verification/proofs/run-proofs.sh`:**
   - `AGDA_FLAGS` gains `-i "$MATHESIS_DIR/verification/proofs/agda" -i .` (`run-proofs.sh:41`; the `-i` pattern is at `:257`).
   - `prover_modules` (`:117`) and the coverage and cone checks (`:203-237`) must sort cone modules three ways:
     - local, meaning under `agda/`;
     - imported, meaning under the mathesis include directory and listed by `receipt_imports`;
     - prover-supplied, meaning exactly the four `Agda.Primitive` names (`:31,55`).
   - Anything else fails loudly.
   - The escape-hatch and pragma scans (`:217-225`) read only `./*.agda`. They must also read the imported cone modules, or the move drops that check on them.
   - `rocq_sources=""`. `run-proofs.sh rocq` exits **3** (OPEN), as the Lean leg does, with "no Rocq source here: the Rocq leg moved home (D13)". Exit 1 means a failed proof in this runner, and would also make `run-proofs.sh all` stop before it reports the Lean leg (C4).
   - The control tables (`:148-160`) drop the 5 Agda and 2 Rocq controls that moved.
4. **§1.1 cone record** in kyq `docs/status/PROOF-STATUS.adoc`, in place of any `ASSUMED` row:
   - root `All.agda`;
   - flags `--safe --without-K --cubical-compatible --no-libraries`;
   - 0 development postulates;
   - library `hyperpolymath/mathesis`;
   - version and pin = the commit;
   - import `:inputs-sha256`.
   - Rationale: "checked, not assumed" (PROOF-POLICY:121-127). kyq's own Agda run typechecks the imported modules under `--safe`, and kyq's 35 grades inherit nothing from mathesis.

---

## 5. Receipt and grade migration

### 5.1 mathesis hooks (`scripts/grade-receipt.sh`), changed in M1 and M2

**`AGDA_ROOTS`** (`:59`): add `CodecModel.agda` (**M2**, C2).

**`receipt_claims`** (`:63-68`), M2: keep the THY-1/APP-1..4 rows exactly as they are, and add generated rows for the 12 claims, `id|proven|theorem|<rocq route>|<rocq state>|unavailable|n/a|<rocq reason>|<lean reason>`.
- `ROCQ_CLAIMS="THY-2 THY-3 THY-5 THY-6 THY-8 THY-10"` take `re-proved|RECONCILED` when every name of the claim is RECONCILED in the register below. Otherwise they take `re-proved|BRIDGE-PENDING`.
- The other six take `unavailable|n/a` with reason "no Rocq re-proof of this claim yet (owed, docs/theory/README.adoc admission step 1)".
- The Lean reason is "no Lean re-proof yet (owed, docs/theory/README.adoc admission step 1)".
- Also keep `ROCQ_RECONCILED` as a script list, as kyq does at `grade-receipt.sh:76-78`, so that the generator cross-checks two independent records.

**`receipt_run_scope`** (`:72-78`), M2: add a line for each prover scoping runs 43498592499, 44190913019 and the PR-0 heal run to `THY-1 APP-1 APP-2 APP-3 APP-4`. Without it, the new claims' lineage would name runs that never checked them (`proof-receipt.sh:156-162`). A run that is still current takes no scope: the generator refuses one. The M1 main run is the current run, and it covers every claim.

**`receipt_header`** (`:82-101`): change "for THY-1 and APP-1 to APP-4" to "for THY-1 to THY-13 and APP-1 to APP-4". Add one sentence: "THY-2 to THY-13 moved home from metadatastician/kyq under owner ruling D13; see docs/status/PROOF-STATUS.adoc, 'Moved home'."

**`receipt_recorded_legs`** (`:163-168`), M2. Replace the "≥2 rows" test with two checks:
- **(a) per claim:** the number of `correspondence `RECONCILED`` leg rows in its section must equal the number of RECONCILED legs `receipt_claims` declares for it. Print the id when that number is at least 1, and die on any mismatch. This keeps THY-1 and APP-1..4 strict: 2 = 2.
- **(b) D19 register,** a port of kyq `grade-receipt.sh:173-200`, over a new "Correspondence register (D13)" table in mathesis PROOF-STATUS, `| Agda theorem | Rocq theorem | Evidence | D19 signer | §2.2 state |`, with one row for each of the 15 names. It refuses:
  - a table that does not list exactly the 15;
  - a state other than BRIDGE-PENDING or RECONCILED;
  - a RECONCILED row whose signer cell is not `session `ID`, YYYY-MM-DD`;
  - a signer cell that names a barred drafting session. `DRAFTING_SESSIONS="01J4QvDfz1YU7QHUKxFJhUN6 <the M2 drafting session id>"`.
- A claim's Rocq leg is RECONCILED iff all its names are.

**`receipt_inputs`, `receipt_trusted_base` and `receipt_invocation`:** unchanged.

**`tests/registry/json-receipt.test.mjs:121`** expects 5 claims in the home receipt. M2 changes that to 17 (C3).

### 5.2 mathesis PROOF-STATUS (M2)

- One `=== THY-n: <title>` section per claim, which `status_sections` parses (`grade-receipt.sh:141-160`). Each has an Agda leg row, a Rocq leg row and a Lean leg row.
  - For the six Rocq claims, the Rocq row uses exactly the existing phrase: `|`PROVEN`, route `re-proved`, correspondence `RECONCILED`.`
  - Lean rows read "unavailable: no Lean re-proof yet, owed".
- **Restated §2.2 common fields:**
  - (c) Agda flags `--safe --without-K --cubical-compatible` (§1.1). Rocq `Num : Type@{CodecSpine.1}`.
  - (d) Agda: the mathesis M1 squash commit. Rocq: the same commit, with file sha256 `8e0531ddd4815f05f7158dd316aba858f1687a8deaac1f0ae8a25f98cd638afc`, which is kyq's `7f542370…3659` without its last 15 lines.
  - (e) Agda 2.7.0.1 and coqc/coqchk 8.18.0 from Guix `8edb9da7052607f17f09007933275b43978fcf9d`. That is the same toolchain as kyq: `build/channels.scm:15-24` against kyq `verification/proofs/channels.scm:17`.
  - (f) the mathesis invocations, and the M1 main run URL with its observed results.
  - (g) `re-proved`, with the same reason.
- **Per-theorem records (a), (b), (h), (i)** carried from kyq PROOF-STATUS:356-431 with module names mapped. Line numbers are unchanged: `KyqOrder.agda:75` becomes `CodecOrder.agda:75`, and `KyqSpine.v:38` becomes `CodecSpine.v:38`. Field (j) cites the identity witness (§5.3) and kyq's signed register at `6ab1249` (kyq PROOF-STATUS:258-290).
- **Section "Moved home (D13)":** one row per kyq id: kyq id, mathesis claim, kyq last commit `6ab124976c190b30b1154f0fcadfe1053a2465d9`, kyq receipt `verification/receipts/kyq-spine_praxis.deed` sha256 `f07d4e4f9419e2f87ecad817a88dd6863f75055aab390130d49ff85acc8aff00`, and the kyq grade derived there (15 PWG-2i, 43 PWG-3). The grades are copied from the reader's output, never typed as new.
- **Summary table:** fix the stale Token text at `:21-24` in the same PR, or in PR-0, as cheap upkeep.

### 5.3 Identity witness, so the comparison can be carried rather than redone *[elegant arm: equivalence as identity]*

New `scripts/check-d13-identity.sh KYQ_AGDA KYQ_ROCQ`, in bash with git, sed and cmp, and no Python. It:
1. clones `https://github.com/metadatastician/kyq` with `--filter=blob:none`;
2. for each row of `verification/proofs/provenance/d13-identity.tsv` (`old-path<TAB>rev<TAB>new-path<TAB>transform`, 15 rows: 7 Agda, 1 `.v`, 5 Agda controls, 2 `.v` controls), runs `git show rev:old` through its transform and compares the result with `new` using `cmp`;
   The transforms are: `sed -E -f d13-rename.sed` for Agda; `sed '/^Print Assumptions /d'` for `KyqSpine.v`; the one extra map line of §1.1 for the Rocq controls.
3. requires the set of Codec files on disk to equal the TSV's new paths;
4. exits 1 on any difference. Its output is `D13 identity: 15 of 15 files equal under the map`.

Run it by hand on the M1 and M2 PRs, put the output in the PR text, and let the signer rerun it (§5.4). A CI job would need a workflow change. It is not in `just check`, because it attests a historical pair, and later cleanups will intentionally diverge. Record its command, revisions and output in field (j).

### 5.4 The 15 PWG-2i and D19

- Run receipts never carry over: the ledger, paths and invocations all differ (receipts.md Q2). mathesis derives PWG-2i again only from:
  - its own M1 main-run Agda and Rocq rows, recorded in M2;
  - and restated records, each signed RECONCILED by a D19-eligible signer.
- The signer is a fresh session Y. Y is not `01J4QvDfz1YU7QHUKxFJhUN6`, not any agent under it, not the session that corrected this design, and not the session that drafted the M2 records.
- **Y's checks:**
  - (i) rerun `check-d13-identity.sh` and see 15 of 15;
  - (ii) check the restated (c) to (g) against the M1 run log;
  - (iii) check that (a), (b), (h) and (i) equal kyq's records under the map;
  - (iv) write the register rows.
- Y does not redo the 15 comparisons unless the owner rules otherwise (Q5).
- Until Y signs, the six Rocq claims derive PWG-3. **Sign inside M2, before merge.** M2's exit gate (§6) refuses a merge that would leave any of the 15 below PWG-2i.

### 5.5 kyq side, what the generator will really do (K1b)

- `THEOREMS` (kyq `grade-receipt.sh:85-108`) is cut to the 35 residual names.
- `ROCQ_REPROVED` and `ROCQ_RECONCILED` become empty.
- `receipt_recorded_legs` prints nothing. The register is kept, as history, under "Moved home (D13)".
- **Agda ledger row** (run 45261060651, at `a06ff20`): it goes stale when the cone changes. Once the K1b run is recorded it is derived `superseded :reason "replaced by the later run <URL>"`, listed under the 35. Its digest and axioms are kept only with `RECEIPT_KEEP_LINEAGE_DETAIL=1`, which needs a standards pin of at least `84c2d1c1` (K1a).
- **Rocq row** (run 51488170558): it stays in `runs.ledger`, under no claim. Tested (C4):
  - the generator still derives a state for it, so a `receipt_inputs rocq` that prints nothing dies with "the rocq leg has no inputs", and one that names the deleted `KyqSpine.v` dies with "not tracked by git";
  - a hook that prints `verification/proofs/mathesis.pin` works: the row is derived stale, shown under no claim, and the 35 derive PWG-3;
  - with that hook `RECEIPT_REQUIRE_CURRENT=1` refuses the receipt for ever, because no Rocq run can come. So leave it unset.
  - The clean fix is upstream: the generator should skip a prover that no claim uses (step S2). Until then use the pin-file hook, with a comment that says why.
- **A stale Agda leg must still fail.** Without `REQUIRE_CURRENT` the 35 would fall to ungraded with only a NOTE. So `check-d13-moved-home.sh` (§6) also refuses a receipt in which any of the 35 is not PWG-3 or better.
- **The 58** leave kyq's receipt. The lineage lives in:
  - the append-only ledger;
  - git history;
  - kyq PROOF-STATUS "Moved home (D13)": 58 rows, kyq id → mathesis claim, mathesis commit, mathesis receipt sha256, and the last kyq receipt and grade.

---

## 6. PR sequence (each with its gates; no grade drops silently)

**Grade-parity guard.**
- A new kyq script, `scripts/check-d13-moved-home.sh`, reads kyq's "Moved home (D13)" table and the mathesis receipt at the pin. It already has the clone from `receipt_ensure_import`.
- It derives each mathesis claim's grade with the pinned reader, through the same reader path kyq's `grade-receipt.sh` uses.
- It exits 1 if any mapped kyq id's mathesis grade is below the recorded kyq grade. The order is PWG-3 < PWG-2i < PWG-2ii < PWG-1.
- It is run by hand in M2, against kyq `6ab1249`, as PR evidence, and wired into kyq `just check` in K1b.

| # | Repo | Content | Gates (all must pass) | Grade effect, stated in the PR |
|---|---|---|---|---|
| K0 | kyq | Docs only. Correct `D13-THEORY-SPLIT.adoc:199-203` and `PROOF-STATUS.adoc:35-37` to the real mechanism (§5.5), name the 12 mathesis claims, and state that every row stays in kyq until K1b. | `just test && just quality` | none |
| PR-0 | mathesis | **Done by others** (#176, #177). Optional: correct the stale Token text in PROOF-STATUS. | `receipt-check` passes at `4c3076c` | none |
| M1 | mathesis | The 7 Agda files, `CodecSpine.v` (507 lines), MANIFEST lines, the 7 controls and `spine_controls_test.sh`, called from `gate_controls_test.sh`, `d13-rename.sed`, `d13-identity.tsv`, `check-d13-identity.sh`, and `--write` (stage the new files first: the generator refuses untracked inputs). No `AGDA_ROOTS` change, no new claims, no workflow or `check-proofs.sh` edit. | `check-proofs` agda, coq and lean4; `gate_controls_test.sh`; `spine_controls_test.sh`; `check-d13-identity.sh` 15 of 15; `just check` | Receipt at HEAD: THY-1 and APP-1..4 stay PWG-3 if the Rocq and Lean legs are still stale. If step 2 of #176 has landed, the Rocq leg goes stale again and they drop from PWG-2ii to PWG-2i until M2. Registry unchanged. |
| M2 | mathesis | After M1's main run is green: the `AGDA_ROOTS` line; the hooks of §5.1; the test count; PROOF-STATUS of §5.2 with the register signed by session Y; then the rows and `just receipt-record ROWS`. The Rocq and Lean rows are those main printed. **The Agda row main printed is refused**, because it was made with the old roots: print it again on the M2 tree with `--run-row agda` for the same run and M1 commit. That run did check the Codec modules, and the git checks re-derive the digest at that commit (C2). | `just check`; generator cross-checks (`proof-receipt.sh:920-940`); the parity guard run by hand: 15 of 15 at PWG-2i or better, 43 of 43 at PWG-3 or better | Receipt at HEAD: THY-1 and APP-1..4 back to PWG-2ii; 6 claims PWG-2i; 6 claims PWG-3 (derived in the dry run) |
| M3 | mathesis | 12 new pins plus the 5 existing pins moved to M2's main commit (ledger seq 5→6 pattern); 12 admissions; `bun scripts/registry/claims-registry.mjs build`; `just theory-ledger "D13: THY-2 to THY-13 moved home from metadatastician/kyq (last kyq receipt verification/receipts/kyq-spine_praxis.deed f07d4e4f9419e2f87ecad817a88dd6863f75055aab390130d49ff85acc8aff00 at 6ab124976c190b30b1154f0fcadfe1053a2465d9; kyq ids in docs/status/PROOF-STATUS.adoc 'Moved home'); kyq withdrawal pending"`; README §"Admitting a theorem" amended per Q2; anchor `:owns` widened at `mathesis_chora.deed:357` to "(THY-1 to THY-13)", then `just claude-md` | `registry-check` (claims-registry check, `theory-ledger.mjs verify`, `bun test tests/registry/`); `just ijson-check`; `just check` | Registry: THY-1 PWG-2ii; THY-2..13 as M2 derives. Both repos now grade the 58 (the window). |
| K1a | kyq | Standards pin only: `745fc74` to at least `c5df5f99`, and `RECEIPT_KEEP_LINEAGE_DETAIL=1`; `--write`. Leave `RECEIPT_REQUIRE_CURRENT` unset (§5.5). | Reader-derived grades identical before and after: confirmed at `c5df5f99` and at `4fb583bb` (15 PWG-2i, 78 PWG-3, 0 ungraded); `just test && just quality` | none |
| K1b | kyq | Delete the 7 generic `.agda` files, `KyqSpine.v` and the 7 moved controls (owner go-ahead, Q9); apply the sed map to `KyqMeasure`, `KyqProfile` and the five controls of §1.2; `mathesis.pin` at M3's commit; the §4 hooks and runner changes; `THEOREMS` cut to 35; "Moved home (D13)" table and §1.1 cone record; parity guard wired; the Rocq step of `.github/workflows/proofs.yml` expects exit 3 (Q11); record the PR's own Agda run; D13 doc marked "moved". | `run-proofs.sh agda` incl. import classification and controls; `check-proof-receipt.sh --import hyperpolymath/mathesis=DIR`; `check-d13-moved-home.sh`; `just test && just quality` | kyq: 35 of 35 PWG-3; 0 of 58 graded in kyq, and all 58 graded in mathesis at their kyq grade or better |
| K2 | kyq | Optional: an echo after the squash merge (§8.5.2), and repin the receipt to the main commit. | as K1b | none |
| S2 | standards | In parallel: the receipt generator skips a prover that no claim uses, with a test (§5.5). kyq can then set `RECEIPT_REQUIRE_CURRENT=1`. | standards gates | none |
| S | standards | Optional and in parallel (Q8): a §8.4/§8.5 amendment for a machine-checked relocation record, e.g. `(relocated :claim … :to … :claim-id … :commit … :receipt-sha256 …)`, and an `origin` field on admissions. | standards gates | none |

**Order.** kyq can only pin a mathesis `main` commit, so mathesis lands first. If K1b landed before M2, the 58 would become ungraded estate-wide. M2's gate stops the 15 landing as BRIDGE-PENDING, which would drop them silently to PWG-3.

**Merging into mathesis `main`.** A new merge cancels the running gate, so nothing else should merge between M1 and the end of its main run.

**The private sibling.** No PR. It may import `CodecLaws` later by the same §4 route. If it becomes public and listed in the census, a "changed" ledger event can repoint THY-12 and THY-13's dependant.

---

## 7. Doctrine 16: which model for which step

**Top-tier (proof work and soundness-critical gate logic):**
- D19 signing by session Y (§5.4).
- kyq `run-proofs.sh` import classification, cone coverage and trusted base (§4.3): an unsealed seam would let a stray module in.
- mathesis `receipt_recorded_legs` and the register signer check (§5.1).
- Review of the admission `theory` and `owner` texts (conditions 1 and 2).
- Later proof waves (§8): 43 Rocq and 58 Lean re-proofs; the generic `Dom = WF` witness; the `KyqMeasure` split at 124/125 and re-parameterising `allnum-canon`, if Q3 moves rows 21 and 81.

**Cheap upkeep (Sonnet or Haiku):**
- K0 and K1a.
- In M1: the sed move, MANIFEST lines, `--write` and the control files.
- In M2: `--record` and the PROOF-STATUS transcription of (a), (b), (h) and (i) under the map. This is mechanical; the witness checks the sources, and Y checks the records.
- In M3: pins, `claims-registry.mjs build`, `theory-ledger` and the README and anchor text.
- In K1b: the deletions, doc tables and the CI step.

---

## 8. Not in this move (recorded so nothing is lost)

- Rows 21 (`canon-measure`) and 81 (`allnum-canon`): Q3.
- The finer module split, comment cleanup to RFC citations, and moving `ValueEq` and `eqN`: optional later mathesis and kyq PRs. Each needs a new run row, and the Rocq comment cleanup changes the sha256 of `CodecSpine.v`.
- The Lean and remaining Rocq legs (Q2).
- Rows 27-32 may be engineering rather than theory under §1 (split.md §7). That is a kyq question that predates D13.
- mathesis lean4 MANIFEST:3 says "Lean 4.15.0", which is stale. The README PROOF-POLICY link at `docs/theory/README.adoc:15` points to `metadatastician/standards`, while CLAUDE.md names `hyperpolymath/standards`. Both are unrelated upkeep.

---

## 9. Owner decisions

Plain questions, the pick first. Each can be answered with the letter.

**Q1. How many entries should the 58 theorems become on the mathesis shelf?**
- (a) **12 grouped entries.** *Pick.* Each is one statement that something relies on, and no grade changes.
- (b) 58 entries, one a theorem. Exact one-to-one ids, but about 38 of them would have no user of their own.

**Q2. The shelf's README asks for Rocq and Lean rechecks before a theorem enters. Rocq covers 15 of the 58, Lean none. Let them in now?**
- (a) **Yes, at the grade they really have, with the missing rechecks written down as owed, and the README changed to say so.** *Pick.*
- (b) No: wait for 43 Rocq and 58 Lean rechecks. kyq keeps all 58 until then.

**Q3. A shelf theorem must have a user. For the 19 translation-validation theorems the only user is kyq itself. Does kyq's own checker count?**
- (a) **Yes.** *Pick.* By the same test, two more kyq theorems (`canon-measure`, `allnum-canon`) may follow in a later move.
- (b) No: those 19 (4 of the 12 entries) stay in kyq.
- (c) Yes for the 19, but keep the other two in kyq and record that this is inconsistent.

**Q4. The rules we would name as users need these properties but do not cite the theorems. Is that enough?**
- (a) **Yes, if every record says "by statement".** *Pick.*
- (b) No: a user must cite the theorem. Then almost nothing can enter yet.

**Q5. Who signs the 15 Rocq comparisons in their new home, and how much must they redo?**
- (a) **A new session that drafted none of this. It checks that the files are the same under the rename, and checks the rewritten details, but does not redo the 15 comparisons.** *Pick.*
- (b) The same, and it redoes all 15. More work; nothing new if the files match.
- (c) No signature needed in mathesis. Faster, but the same grade would rest on less.
- The signer of 2026-12-25 is not barred by the rule's text, but "a fresh agent session" reads better as a new one, so the pick is a new one. Whether the rule should also cover THY-1 can wait.

**Q6. What should the files be called in mathesis?**
- (a) **Neutral names (`CodecOrder`, `CodecValue`, …).** *Pick.* The shelf is for theory no one system owns.
- (b) Keep the `Kyq…` names.
- (c) Neutral names, and rewrite the comments now as well. The sameness check gets weaker.

**Q7. How should kyq use the moved files?**
- (a) **Fetch them from one fixed mathesis commit, recorded in kyq's receipt.** *Pick.* Tested; a changed file is refused.
- (b) Keep a copy in kyq with checksums.
- (c) A git submodule.
- (d) A Guix package, on top of (a), later.

**Q8. The proof policy has no way to record that a theorem changed home. What do we do?**
- (a) **Go ahead with a written "Moved home" table in both repositories, and propose the missing rule to standards at the same time.** *Pick.*
- (b) Wait for the rule.
- (c) Written table only, no rule.

**Q9. May the moved files (7 Agda, 1 Rocq, 7 controls) be deleted from kyq?**
- (a) **Yes, but only after mathesis `main` is green with all 58 graded no lower than in kyq.** *Pick.* They stay in kyq's git history.
- (b) No: keep a copy. Two homes for one theorem, and kyq's gate refuses unlisted files.

**Q10. May mathesis's own description change to say it owns THY-1 to THY-13, along with the README change of Q2?**
- (a) **Yes, in the pull request that admits them.** *Pick.*
- (b) No. Then the shelf and its description disagree.

**Q11. After the move kyq has no Rocq proof. What happens to its Rocq step in CI?**
- (a) **Keep the step, but make it expect "no Rocq proof here", as the Lean step already does.** *Pick.* If a Rocq file comes back, the step fails until it is wired in.
- (b) Remove the step.
- No branch rule depends on it: the step is part of a larger job, and `main` had no required status checks when read on 2026-12-28.
