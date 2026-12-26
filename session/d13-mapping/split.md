# D13 split analysis (label: split)

Inputs, read-only: kyq `6ab1249`, mathesis `857b8b5`, kyx `e40d951`, standards `d11542d` (public clone at `/tmp/claude-0/s/136293569750/scratchpad/d13/standards`). Nothing was edited in any repo. I typechecked nothing: every finding below comes from reading the sources, and no checker was run.

## 0. Summary

* **The split falls on module boundaries. The D13 cut is sound by the import graph.** The generic set {Prelude, Order, Value, Unique, Recursive, Codec, Model} is downward-closed: no generic module imports `KyqMeasure` or `KyqProfile`. The two profile modules import only generic ones. No generic theorem depends on a kyq-profile definition.
* **`Num` already needs no further parameterisation.** `KyqValue (Num : Set)` is abstract (`KyqValue.agda:23`). The I-JSON number profile is a separate record, `NumIface` (`KyqProfile.agda:43-51`: `intForm`, `safe`, `show`, `show-val`), and only `KyqProfile` uses it.
* **Three modules still mix generic and profile material.** None of the mixing affects a generic census row (§3):
  * `KyqPrelude`: profile-only arithmetic.
  * `KyqMeasure`: a generic `Measure`/`canon-measure` beside the R3 instances.
  * `KyqProfile`: the generic `ValueEq`, plus a generic-in-P `AllNum`/`allnum-canon` placed inside `Lift (I : NumIface)`.
* **One row is labelled inconsistently: row 81, `allnum-canon`.** By statement and by graph it is exactly the `canon-measure` case: generic, with only kyq-profile dependants. It should read *kyq, BORDERLINE*, which makes BORDERLINE 8 of 93. The generic count stays 58 of 93.
* **The `toy-*` rows (88-93) are forced into kyq by the import graph,** not borderline by condition 3. Moving them would drag the number profile along.
* **All 15 Rocq theorems are generic.** `KyqSpine.v` moves whole. kyq keeps no Rocq file (§5).
* **Condition 3 dependants are weaker than the ruling's wording.** kyX at `e40d951` depends on none of the spine.
  * The canonical-form family has an estate-rule dependant: standards JSON-POLICY J-1, though by statement only.
  * The TV family's only consumer is kyq itself.
  * The Faithful≈ family has no consumer anywhere. kyX states the property in prose and plans an Agda model.
  * The test the D13 file applies to `canon-measure` ("fails condition 3 until a dependant outside kyq is named") would, applied evenly, also catch the TV and Faithful≈ families (§6). This report does not decide that.

## 1. Module import graph (Agda)

From the `module`/`import` lines:

```
KyqPrelude                                   (no imports; Agda.Primitive only)
KyqOrder      <- KyqPrelude                  KyqOrder.agda:15
KyqValue Num  <- Prelude, Order              KyqValue.agda:25-26
KyqUnique Num <- Prelude, Order, Value       KyqUnique.agda:19-21
KyqRecursive  <- Prelude, Order, Value, Unique          KyqRecursive.agda:24-27
KyqCodec      <- Prelude ONLY                KyqCodec.agda:62
KyqModel Num  <- Prelude, Order, Value, Codec, Recursive (using _~_; ker-sound)   KyqModel.agda:32-36
-- profile side --
KyqMeasure Num <- Prelude, Order, Value      KyqMeasure.agda:35-37
KyqProfile    <- Prelude, Order, Value (unopened; instantiated at Num and at Tok), Codec   KyqProfile.agda:38-41
All           <- all nine                    All.agda:9-17
```

Controls (`verification/proofs/agda/controls/`):

| Control | Imports | Side |
|---|---|---|
| `CanonRespNoWF` | Value, Recursive | generic |
| `IsortUniqueNoDistinct` | Value, Unique | generic |
| `MalleableCheck` | Value, Codec, Model | generic |
| `TvSoundValidity` | Codec | generic |
| `UnsortedIsNF` | Value | generic |
| `LargeFloatClosed` | Profile | kyq |
| `KInForce`, `PlantedPostulate`, `PlantedTerminating` | Prelude | runner hygiene (flags); not tied to any theorem |
| `runner/KyqStray`, `runner/LexDecoys`, `runner/LexHidden` | — | runner hygiene |

Rocq controls: `rocq/controls/OneArgCanonOfInput.v` and `UnsortedIsFixed.v` (both `Require Import KyqSpine`) are generic. `rocq/controls/runner/Stray.v` is runner hygiene.

The D13 claims at `D13-THEORY-SPLIT.adoc:59-65` are confirmed: "KyqCodec (imports only KyqPrelude)", "None of them imports KyqMeasure or KyqProfile", and "KyqMeasure and KyqProfile … import only generic modules".

The census matches too:
* The 93 row names in the D13 table are exactly the 93 `(claim :id …)` of `verification/receipts/kyq-spine_praxis.deed`, by set comparison.
* All 93 `file:line` anchors in the table land on the named definition.
* `PWG-2i` holds for exactly the 15 Rocq-covered ids. The other 78 are PWG-3.

## 2. Theorem-by-theorem check against the graph and the admission rule

Admission rule (`mathesis/docs/theory/README.adoc:12-22`): (1) it is theory by PROOF-POLICY §1, (2) no single system owns it, (3) an estate rule, vocabulary or interface depends on it, and the record names that dependant. The §1 test (standards `3-practice/PROOF-POLICY.adoc`, the paragraph after the §1 table) is: "if the statement names a type, function or wire format of one repository, it is engineering … If it would be true of any implementation, it is theory."

| Rows | Module | Depends on | D13 side | Graph check | Admission check |
|---|---|---|---|---|---|
| 1-3 (leq) | KyqOrder | Prelude | generic | ok | (1) RFC 8785 §3.2.3 order; (2) third-party RFC; (3) see §6 |
| 4-10 | KyqValue | Order | generic | ok | as above |
| 11-13 | KyqUnique | Value | generic | ok | 13 is RFC 7493 §2.3 distinct names, which is not the *number* profile, so generic under the ruling |
| 14-20 | KyqRecursive | Unique | generic | ok | as above |
| 21 `canon-measure` | KyqMeasure:107 (`Measured`) | Value only (record `Measure`, `Fold`) | kyq, BORDERLINE | generic by graph | fails (3) as D13 says; consistent |
| 22-32 | KyqMeasure | R3 instances `depthM/nodesM/bytesM`, `utf8`, `≤ᵇ` | kyq | ok | names kyq's oracle `conformance/src/budgets.js` (KyqMeasure.agda:11-12, 128-129) |
| 33-49 | KyqCodec | Prelude | generic | ok | format-agnostic: no JSON at all |
| 50-70 | KyqModel | Value, Codec, Recursive | generic | ok | inherited dependants, as D13 lines 45-55 already note |
| 71-80, 82-87 | KyqProfile | `NumIface`, `Profile`, `Lift`, `DomR3` | kyq | ok | the number profile and R3 |
| **81 `allnum-canon`** | KyqProfile:404, inside `module Lift (I : NumIface)` (:303) | `VN.insert/isort/canonO`, `leq`, and `AllNum P` over `NumIface.Num` only | **kyq** | **generic by graph** | **generic by statement** (∀ P: canon keeps every leaf predicate). Only kyq dependants (`profile-roundtrip` :483, `profile-closure` :486, `profile-gate-closure` :499). This is the `canon-measure` case, so it should be *kyq, BORDERLINE*, not plain *kyq*. |
| 88-93 `toy-*` | KyqProfile:544-570 | `toy : NumIface` (:151), `ToyLift`, `ToyGate` | kyq, BORDERLINE | **forced to kyq** | they import the profile toy. Moving them would move the number profile into mathesis, against the ruling. The label "BORDERLINE … built on the profile toy" (row 88) is correct in effect, but the reason is the graph, not condition 3. |

No generic row is misclassified; every generic row passes the graph test. The single correction is row 81 (BORDERLINE 7 → 8 of 93; generic stays 58 of 93).

Some named results are not census rows: `closure-parses` KyqCodec.agda:189, `declared-from-lossless` :314, `~-sym`/`~-trans` KyqRecursive.agda:200/245, `unsorted-moved` KyqModel.agda:143, `dup-breaks-determinism` KyqUnique.agda:368, `r3-gate`/`hole-refused` KyqProfile.agda:87/96, and `toy-hole`/`toy-value-hole` :158/:509. They move with their modules as lemmas, not as claims. This is consistent with the receipt.

## 3. What must be split or parameterised

1. **`Num` versus the I-JSON number profile: no change needed.** `Value` has `num : Num → Value` (KyqValue.agda:31). `_~_` compares numbers by `≡` (KyqRecursive.agda:40). `Measure.mnum : Num → ℕ` (KyqMeasure.agda:70). The profile enters only through `NumIface` (KyqProfile.agda:43). The Rocq leg agrees: `Variable Num` (KyqSpine.v:25).
2. **`KyqPrelude` is generic, but carries profile-only helpers.**
   * The helpers are `if_then_else_` (:60), `nothing≢just` (:110), the arithmetic section `_+_`…`+-swap` and `max`…`max-swap` (:117-170), and `_≤ᵇ_` (:172-176, commented "used for budgets and the safe range").
   * By grep, these are used only in KyqMeasure and KyqProfile. KyqCodec's only "max" is in a comment.
   * Cleanest cut: the generic prelude keeps what the seven generic modules use, and a kyq-side prelude, or the residual `KyqPrelude` importing the generic one, keeps the rest.
   * These are facts about ℕ, not profile facts, so leaving them in the generic prelude is also sound. It is only less tidy.
3. **`KyqOrder.eqN`/`eqN-sound`/`eqN-refl` (KyqOrder.agda:157-173)** is commented "used to decide distinct member names", but only `KyqProfile` (`ValueEq`, `tokEq`) uses it. It belongs with whichever module hosts `ValueEq`.
4. **`KyqProfile.ValueEq` (KyqProfile.agda:171-297)** is decidable equality of value trees, given equality on the leaves. It depends only on `KyqValue A`, and it holds no census row. It is generic infrastructure that kyq's `Gate` consumes (:495), and it belongs beside the value algebra on the generic side.
5. **`KyqProfile.Lift`'s `AllNum`/`allnum-insert`/`allnum-isort`/`allnum-canon` (:352-367, :394-419)** use only `NumIface.Num`. Re-parameterise them by `(Num : Set)`, outside `Lift`. Then either keep them in kyq (row 81 BORDERLINE), or put them beside `canon-measure` if a dependant outside kyq is ever named.
6. **`KyqMeasure` splits cleanly at line 124/125.** Lines 39-123 (`Fold`, `Measure`, `Measured`, `canon-measure`) are generic and need only `Value`. Lines 125-231 are the R3 instances, the oracle checks and `Budget`/`verdict`. Under the primary reading the whole module stays in kyq, so the cut is optional until row 21 gains a dependant outside kyq.
7. **`KyqCodec` splits cleanly at line 231/232.**
   * Lines 64-229 hold `Format`, `Laws`, `RefCheck` and TV.
   * Lines 232-370 hold `Crossing`, `Faithful≈`, `FaithfulSem`, `DeclaredLoss`, `LossLaws` and `Compose`. `Crossing` uses only `Laws`.
   * The two halves are the TV and Faithful≈ families, which have different (candidate) dependants (§6). Separate modules would give each admission record its own module and cone. This is a suggestion, not a requirement.
8. **Comments and vocabulary in the generic modules are kyq's.** The generic modules cite kyq ids: "kyq JCS-1" (KyqUnique.agda:12), JCS-5(a)/JCS-6/JCS-10, "verify-logic L1/L2/L3/L7/L8", F-2, "owner ruling R3" (KyqCodec.agda:4, 155) and the KYAML header gap (KyqCodec.agda:26-32). The prefix `Kyq*` appears in module names and in the controls `KyqStray` and `KyqProofs`.
   * Mathesis IS "the theory that no single system owns", so the moved text should cite RFC 8785/7493 sections.
   * kyq should keep its id mapping (JCS-n → mathesis theorem) on its own side, in `docs/PROOF_OBLIGATIONS.adoc`.
9. **Non-vacuity gap after the move.** `KyqModel`'s witness is degenerate: total parser, `Dom = ⊤` (KyqModel.agda:7-8, 112-115). The only witness with a partial parser and a proper `Dom`, where the refusal and `Dom` parts of TV bite, is `toy-gate`/`toy-tv-*`, and those stay in kyq. The mathesis shelf would then show non-vacuity only degenerately.
   * Option A, the more elegant long-term one (doctrine 15): a generic second witness in the model module, built with no number profile. It would use `Bytes = Value` and `Dom = WF` (distinct names, decidable through `ValueEq.eqKey`), with `p` refusing non-WF input.
   * Option B: accept the degenerate witness and cite kyq's toy witness from the admission record.
   * This report does not choose.

## 4. Proposed generic module set (mathesis) and residual kyq set

Mathesis conventions, as observed:
* modules are flat, CamelCase, with a family prefix (`TokenLattice`, `TokenMonotone`…; `verification/proofs/agda/MANIFEST`);
* the Rocq directory is `coq/` and the Lean directory is `lean4/`;
* each gated module is listed in `<prover>/MANIFEST`, and there is no `All.agda`;
* proofs carry the same SPDX licence as kyq's (MPL-2.0, `TokenLattice.agda:2`), so the move needs no licence change. Licence headers stay owner-manual (doctrine 6).

The toolchains match: agda 2.7.0.1 and coqc 8.18.0 from Guix `8edb9da` in both repos (`mathesis/verification/receipts/theory_praxis.deed`; `kyq/verification/proofs/channels.scm:17`). kyq adds `--no-libraries`.

Names are proposals for mathesis to accept or rename. They drop `Kyq`. `Jcs*` is used for the JSON canonical-form family, and `Codec*` for the format-agnostic TV and Faithful≈ family, which imports no JSON.

| Proposed mathesis module | From | Contents | Census rows |
|---|---|---|---|
| `CodecPrelude` | KyqPrelude, trimmed (§3.2) | equality, ⊤/⊥/¬, Bool/∧, ℕ, List, ×, Σ, ⊎, Maybe/`just-inj`, ⇔, `∧-l/r/i`, `true≢false` | — |
| `JcsOrder` | KyqOrder (with or without `eqN`, §3.3) | RFC 8785 §3.2.3 member order | 1-3 |
| `JcsValue` | KyqValue | value algebra over abstract `Num`, `canon`, NF | 4-10 |
| `JcsValueEq` | KyqProfile.ValueEq (171-297) | decidable value-tree equality | — |
| `JcsUnique` | KyqUnique | one-level uniqueness and the distinct-name countermodel | 11-13 |
| `JcsKernel` (or `JcsRecursive`) | KyqRecursive | `_~_`, WF, `canon-resp`, `nf-unique`, `ker-canon` | 14-20 |
| `CodecTV` | KyqCodec:64-229 | `Format`, `Laws`, `RefCheck`, TV | 33-42 |
| `CodecCrossing` | KyqCodec:232-370 | `Crossing`, `Faithful≈`, `DeclaredLoss`, FID-1 | 43-49 |
| `CodecModel` | KyqModel | model, countermodels and (optionally) the WF-domain witness of §3.9 | 50-70 |
| (later, only with a dependant outside kyq) `JcsMeasure`, `JcsLeaves` | KyqMeasure:39-123; AllNum part of Lift | `canon-measure`; `allnum-canon` re-parameterised by `Num` | 21, 81 |

Residual kyq set (imports the generic modules at a pinned mathesis commit, through a receipt `(import :repository "hyperpolymath/mathesis" :commit … )` clause, PROOF-POLICY §8.5.1 "Imported repositories"):

* `KyqPrelude` (residual): `if_then_else_`, `nothing≢just`, the ℕ arithmetic and `_≤ᵇ_`, importing `CodecPrelude`.
* `KyqMeasure`: rows 21-32, importing `JcsOrder`/`JcsValue`.
* `KyqProfile`: rows 71-93 without `ValueEq`, importing `JcsOrder`, `JcsValue`, `JcsValueEq`, `CodecTV`.
* `All.agda`: importing only the residual modules. Its cone reaches the mathesis modules through the include path.
* Controls: `LargeFloatClosed` plus kyq's runner-hygiene controls. The six generic controls (five Agda, two Rocq; §1) move with their theorems. Mathesis has no proof negative-control set today: none was found under `verification/`. It needs its own runner-hygiene controls, adapted to its runner, not moved. Controls are recorded, never graded (PROOF-POLICY §8.5.4).

Module names must not collide across the two include roots. That is a second reason for the rename.

## 5. Rocq leg: all 15 theorems are generic; how `KyqSpine.v` splits

The 15 Rocq theorems (KyqSpine.v:2-13; `Print Assumptions` :508-522) are rows 1-6, 11-14, 16, 33-35 and 59, and every one is generic. kyq therefore keeps no Rocq file. Its Rocq runner and `controls/runner/Stray.v` stay for a future Rocq leg of the 35 profile theorems (ULTRAPLAN §12.4), which would import the mathesis `.v` files at the pin.

| Proposed `coq/` file | KyqSpine.v lines | Theorems |
|---|---|---|
| `JcsOrder.v` | 27-81 (`key`, `leq` :30, lemmas :38/49/65) | leq_total, leq_antisym, leq_trans |
| `JcsUnique.v` | 83-224 (`Section Sort`, payload `A`) | sorted_unique :161, isort_unique :190, no_unique_without_distinct :210 |
| `JcsValue.v` | 226-336 (`value` :229, `canon`, NF, VInd) | canon_nf :298, nf_fixed :322, canon_idem :332 |
| `JcsKernel.v` | 338-446 (`sim` :343, WF :355) | canon_resp :435, nf_unique :439 |
| `CodecTV.v` | 448-495 (`Section TV`) | tv_sound, tv_complete, tv_iff |
| `CodecModel.v` | 497-504 | one_arg_not_tv :500 |

Three notes for the statement comparison, which must be redone in mathesis:

* (a) `Section TV` uses none of `Num`. Once the enclosing section closes, Coq abstracts only the variables a definition uses, so `CodecTV.v` stands alone, as `KyqCodec` does in Agda.
* (b) Rocq `one_arg_not_tv` is stated over `NF` and `canon` directly (:500), not over the model `Format`. Agda states it with `checkNF o ≡ true → o ≡ c i` (KyqModel.agda:176). In Rocq it is really a `JcsValue` fact. The statement shape differs and is recorded in kyq's correspondence register.
* (c) Rocq `no_unique_without_distinct` is stated for any payload `A` with `a ≠ b` (:210), which is more general than Agda's (KyqUnique.agda:371).

Grades do not travel. kyq's `RECONCILED` signatures (PROOF-STATUS.adoc:21-22, register :254) are the statement comparison for kyq's receipt only. In mathesis, each Rocq leg needs a fresh run, a fresh comparison and a D19-admissible signature before the canon reader derives PWG-2i again. D13-THEORY-SPLIT.adoc:199-203 says the same.

Mathesis admission also asks, procedurally, for a Lean re-proof before admission (README.adoc:66-69). Lean covers 0 of 58 today. `just registry-check` does not test for legs (scripts/registry/theory.mjs:31-53); it tests the admission and dependant record only.

## 6. Condition 3: named dependants per generic family

The admission record holds **one** dependant `{repository, path, rule}` (theory.mjs:18-19, 45-49). The repository must be public **and listed** in `docs/atlas/census/repos.jsonl` (theory.mjs:48). `metadatastician/standards` (repos.jsonl:437) and `metadatastician/kyq` (:422) are listed. `metadatastician/kyx` is **not**, so a kyX dependant would fail `just registry-check` until the census is refreshed.

**A. Canonical form, order, uniqueness (rows 1-20; 20 of 58).**
* standards: `3-practice/JSON-POLICY.adoc`, Rule J-1 (lines 37-49): "no duplicate member names … members sorted by UTF-16 code unit". The verdict "canonical when its bytes are the JCS form of a valid I-JSON document" (lines 189-190) presupposes a total order and a unique canonical form for distinct-named input. That is `leq-*`, `nf-unique`, `canon-resp`, and `no-unique-without-distinct` for the proviso. The dependence is **by statement**: J-1 does not cite the spine. This is the D306 dependant D13 names (D13-THEORY-SPLIT.adoc:34-36).
* kyq: `docs/PROOF_OBLIGATIONS.adoc` Thm JCS-1 (:254), JCS-5 (:279), JCS-6 (:286); `docs/ULTRAPLAN.adoc:888` (the W9 Pearlite contracts state "member order, duplicate-key refusal, canon idempotence").
* kyX: **none.** The only JCS reference in kyX is the estate gate script that every repository runs (`benches/template_bench.sh:34`, `scripts/check-ijson-jcs.sh`), which consumes J-1, not the theorems.
* `hyperpolymath/ijson-jcs` (the J-1 implementation): not checked here, so not claimed.

**B. Two-argument TV, gate and closure (rows 33-42, 50-56, 58-59; 19 of 58).**
* kyq: `conformance/tv/tv.js:18` states `tv(in,out)=OK ⇔ in ∈ Dom ∧ out = c(p in)`, which is `tv-iff`. That file calls itself "UNVERIFIED … the executable design of the later verified Idris2 checker" (:4-5) and is ungraded test evidence (ULTRAPLAN.adoc:880). Other kyq references: ULTRAPLAN.adoc:886 (W4 runs `tv.js`, "TV-1"); TV-1 is only a *proposed* id (ULTRAPLAN.adoc:914, D18 not ruled).
* kyX: **none.** There is no TV in `src/`, tests or docs at `e40d951`.
* standards: no rule found that names translation validation. The only hit, `docs/proposals/guest-region-contract.adoc:232`, is unrelated.
* So the only consumer is kyq. Whether kyq's gate counts as "an estate interface", as the routing rule `3-practice/DATA-FORMAT-ROUTING.adoc` §2 makes kyq the estate's gate, is for the admission record to argue.

**C. Faithful≈, declared loss, FID-1 (rows 43-49, 57, 60-70; 19 of 58).**
* kyX, **by statement only**: `kyx_chora.deed:574` (`unique-strength`: "every field preserved by table or recorded as dropped, never invented"), and the unstarted plan `docs/status/ROADMAP.adoc:43-44` ("an Agda model of the smallest family's field table (source recoverable from carried fields and residue)"). kyX's `verification/proofs/agda/` holds only the template `Properties.agda` (MANIFEST:7). It neither imports nor cites the spine, as D13-THEORY-SPLIT.adoc:37-41 already records. kyX does not depend on any of this today.
* standards, candidate by statement: `1-formats/deed/mappings/README.adoc:16-23` (field table: "Anything not in the table does not translate"; drop doctrine). This is the rule kyX implements, but it does not cite the spine.
* kyq: no consumer. FID-1 is a proposed id only (ULTRAPLAN.adoc:914). kyq has no converter claim that uses `Crossing`.

**Consistency point, not decided here.** D13 keeps `canon-measure` in kyq because "only the R3 budgets depend on it … until a dependant outside kyq is named" (D13-THEORY-SPLIT.adoc:73-75). Applied evenly:
* family B also has no wired dependant outside kyq;
* family C has no wired dependant at all;
* only family A has an estate-rule dependant (by statement).

The ruling's premise that "kyq AND kyX depend on" the generic theory holds for kyX only as an intention, not a dependency. If the admission records require a wired dependant, the immediately admissible set is family A (20 of 58, before the Lean legs). B and C wait for kyq's TV-1/FID-1 to be accepted (D18), and for kyX to cite them and be listed in the census. If by-statement dependants count, all 58 qualify once each record says "by statement". The owner or the admission record must choose.

## 7. Other observations (outside the brief, reported, not acted on)

* PROOF-POLICY §1 calls a statement that names a function of one repository engineering. The residual rows 27-32 name kyq's oracle (`conformance/src/budgets.js`, KyqMeasure.agda:11-12, 179). After the split, the theory/engineering status of the kyq-profile residual, which is now graded PWG-3 on the theory ladder (§8.1), may need revisiting. That question predates D13.
* A theorem the move could add (doctrine 15, optional): an implementation-independence form of uniqueness. It would read: "any `f` with `WF v → WF (f v)`, `WF v → NF (f v)` and `WF v → f v ~ v` equals `canon` on WF values", and follows from `nf-unique`, `~-canon` and `canon-wf` with `~-sym/~-trans`. It states condition 1 ("true of any implementation") literally for family A, where today's statements name the model's own `canon`. `WF (f v)` must be a hypothesis, because `~` does not preserve WF (for example `obj[(k,a)] ~ obj[(k,a),(k,a)]`).
