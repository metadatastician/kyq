# D13 / receipts: how grades and receipts migrate when the generic spine moves to mathesis

> Working map of 2026-12-26, kept as it was read then, apart from removing a private repository's name and details. Where it differs from `design.md` or `critiques.md` (2026-12-28), those two are right.

Sources read (read-only): kyq `6ab1249` (`6ab124976c19…`), mathesis `857b8b5`, standards `d11542d` (HEAD, cloned to scratch). Cited `PROOF-POLICY` lines are standards HEAD `3-practice/PROOF-POLICY.adoc`. Cited `proof-receipt.sh` lines are standards HEAD unless a pin is named.

**Pins differ.** kyq pins standards `745fc744` (2026-11-18): `scripts/grade-receipt.sh:27`. mathesis pins `b8b20d66` (2026-12-08): `scripts/registry/claims-registry.mjs:81`.

**Ground truth I ran.** The kyq receipt `verification/receipts/kyq-spine_praxis.deed` (sha256 `f07d4e4f…aff00`) was read by the canon reader at three standards commits: kyq's pin `745fc74`, mathesis's pin `b8b20d6`, and HEAD `d11542d`. All three derive **PWG-2i 15 of 93, PWG-3 78 of 93, ungraded 0 of 93**. Its `:source-commit` is `a06ff204…`.

**What I did not run.** No generator `--write` or `--check`, and no Agda or Rocq runs. Every claim below about what the generator would do after the move comes from reading its code, unless it says otherwise.

---

## Headline findings

1. **Policy has no rule for a theorem that changes home repository.**
   - "Superseded" is only a *run-receipt* state. It is derived between passing runs of one leg, in one home ledger, ordered by that home's git ancestry: PROOF-POLICY:822-831, 1064-1073; `proof-receipt.sh:494-555`, which dies at :540/:544 when it cannot order commits.
   - The reader has no claim-level state at all (`deed_lint.js:909-920`: the vocabulary has `receiptState` only).
   - So the wording in kyq `docs/architecture/D13-THEORY-SPLIT.adoc:199-203` and `docs/status/PROOF-STATUS.adoc:35-37` ("the generic rows' kyq receipts become `superseded`, with a reason") **cannot be produced by the shared generator** as written. That wording is an overclaim of the mechanism and should be corrected (details in Q1).
2. **Fresh mathesis receipts are required, not optional.**
   - kyq ledger rows cannot enter mathesis's ledger: the generator cannot order kyq commits in mathesis (`proof-receipt.sh:536-541`).
   - The §8.5.3 manifest checks run at `:commit` in the *home* clone (PROOF-POLICY:1180-1183).
   - The input digest covers paths, so even a byte-identical move changes it (PROOF-POLICY:963-968).
3. **The 15 RECONCILED states do not carry over automatically.** The §2.2 record includes the source revision, versions and invocation (PROOF-POLICY:413-419). The record lives in the home proof-status file (PROOF-POLICY:895-903), and mathesis's generator cross-checks it against *mathesis's* legs record (`proof-receipt.sh:1030-1040`; mathesis `scripts/grade-receipt.sh:163-168`). The proposition-level content can be carried. Fields (d) to (g) must be restated, and someone must attest to it. Whether D19 needs a new signer is an owner question.
   - D19 bars the drafting session `01J4QvDfz1YU7QHUKxFJhUN6`: kyq `scripts/grade-receipt.sh:79-83`, `PROOF-STATUS.adoc:195-201`.
   - **This workflow carries that session's id** (it is in this run's commit attribution). So neither this run nor its subagents can sign.
4. **The policy-native import mechanism already exists**: §8.5.1 "Imported repositories", owner ruling 2026-11-14, PROOF-POLICY:1001-1024. It comes with generator hooks `receipt_imports` and `receipt_ensure_import` (`proof-receipt.sh:161-168`, present at kyq's pin) and checker support `--import OWNER/REPO=DIR` (`check-proof-receipt.sh:12-53, 121-143`). Option (b) below is that mechanism.
5. **mathesis's own rules block a naive admission.**
   - Its README procedure re-proves in Rocq *and* Lean before admission (`docs/theory/README.adoc:24-25, 66-67`). Lean covers 0 of 58 and Rocq 15 of 58 (`D13-THEORY-SPLIT.adoc:191-194`).
   - Its receipt hook hardcodes both legs RECONCILED for every claim (`grade-receipt.sh:63-68`), and its legs record needs two RECONCILED rows (`:166-167`).
   - Its census inventory has no entry for the private sibling repository, so an admission that names it as the dependant is refused (`scripts/registry/theory.mjs:47`; `docs/atlas/census/repos.jsonl` lists kyq and standards as public, and not that one).

---

## Q1. Fresh mathesis receipts, and what exactly happens to kyq's rows

### mathesis side: fresh receipts from mathesis CI runs (required)

**Run ledger** `verification/receipts/theory_runs.ledger`. Append a new row per prover from a mathesis CI run on mathesis `main`, through `bash scripts/grade-receipt.sh --run-row … ` and then `--record`. The row format is `proof-receipt.sh:121-142`: prover | run | commit | checker | invocation | inputs sha256 | reported | state | reason | axioms [| imports [| trusted base [| image]]].

**Receipt** `verification/receipts/theory_praxis.deed`, per moved claim, in the §8.5.1 shape (PROOF-POLICY:916-934):

- `(claim :id <mathesis id> :pwg <derived> :foundation-diverse #f …)`
- Agda leg: `(leg :prover agda :route source :token proven :state …)` with `(receipt :run … :commit <mathesis main> :checker … :invocation … :inputs-sha256 … :state current (inputs-manifest …) (axioms))`
- Rocq leg: `(leg :prover rocq :route re-proved :token proven :state RECONCILED|BRIDGE-PENDING …)` with its own fresh receipt.
- Lean leg: `(leg :prover lean :route unavailable :reason "…")` until a Lean leg exists.
- `(trusted-base …)` becomes the union of what the cones reach.
- Rule: mathesis's hooks must change first. `AGDA_ROOTS` (`grade-receipt.sh:59`), `receipt_claims` (`:63-68`, which hardcodes both legs RECONCILED) and `receipt_recorded_legs` (`:166-167`, which needs ≥2 RECONCILED rows) do not admit a claim that has Rocq only, or neither leg.

**Claim pin** in `docs/atlas/claims/claims.jsonl`. The fields are closed: `id, repo, claim, kind, statement, status_doc, agda{module,names}, shelf:"theory", source_commit, receipt{path,sha256}` (`claims-registry.mjs:67-68, 159-167`).

**Admission** in `docs/theory/admissions.jsonl`. The fields are closed: `id, admitted, theory, owner, dependant{repository,path,rule}` (`theory.mjs:18-19, 37-48`). **There is no field for a previous home.**

**Theory ledger** `docs/theory/ledger.jsonl`. It is written only by `just theory-ledger` (README:46-49). Its fields are closed: `seq, date, event(admitted|changed|withdrawn), id, pwg, receipt{commit,path,sha256}, admission_sha256, changes, note` (`theory-ledger.mjs:26-28`). The only place for kyq provenance is the free-text `note`. It should give:
- `metadatastician/kyq` at the last kyq commit that graded the theorem;
- the kyq receipt path and its sha256 at that commit (today `f07d4e4f…` at `6ab1249`);
- the kyq claim ids, the kyq grade, and a pointer to the kyq PR that withdraws them.

Not machine-checkable: a gap (see Q4 step S).

### kyq side: what the pinned generator will actually do

kyq's ledger is append-only. A row is never changed: `proof-receipt.sh:415-429`, `runs.ledger:2-3`. `--record` refuses "a run the ledger already holds". So "superseded with a reason" cannot be typed onto the existing rows. A typed-superseded row would need a run the ledger does not already hold.

**Agda row** (run 45261060651 at `a06ff20`). It becomes `stale` as soon as the cone changes (`proof-receipt.sh:507-511, 580`). Once a new kyq Agda run is recorded, it becomes derived `superseded :reason "replaced by the later run <URL>"` (`:546-555`). By default it is listed under every claim that still has the leg, which is the 35 kyq-profile claims (`:179-186` `receipt_run_scope`).
- Rule: RECEIPT_KEEP_LINEAGE_DETAIL is **not available at kyq's pin `745fc74`**. It arrived in standards `84c2d1c1`, 2026-11-24; the generator at `745fc74` has 0 occurrences of it.
- With a pin bump and `RECEIPT_KEEP_LINEAGE_DETAIL=1`, the superseded receipt keeps `:inputs-sha256 "466fd554…"` and `(axioms)`. Its manifest is kept only if the current `receipt_inputs` hook rebuilds it to that digest (PROOF-POLICY:1075-1083). After the move the hook's cone differs, so it is written without the manifest, with a NOTE.

**Rocq row** (run 51488170558 at `a33f2fe`). All 15 Rocq-covered theorems are generic (`D13-THEORY-SPLIT.adoc:69-70`), so after the move no kyq claim has a Rocq leg. The row stays in `runs.ledger` but appears under **no** claim of the receipt. Whether the generator fails or skips when `receipt_inputs rocq` names a deleted `KyqSpine.v` is **unverified**. Expect a loud failure in the digest script ("not a file at COMMIT", `proof-inputs-sha256.sh:70`), and change the hook.

**The 58 generic claims** leave kyq's receipt entirely. `receipt_claims` and `receipt_status_ids` must agree, or the generator dies (`proof-receipt.sh:1017-1028`). Nothing in the receipt says where they went.

**So the exact kyq-side lineage today is:**
- the append-only `runs.ledger` rows;
- the git history of the receipt;
- a hand-written "Moved home (D13)" table in kyq `docs/status/PROOF-STATUS.adoc`, one row per id: kyq id → mathesis claim id, mathesis commit, mathesis receipt path and sha256, last kyq receipt commit and sha256, and kyq's last derived grade. The grade is copied from the reader's output, never typed as new.

A machine record of relocation needs a standards change; see Q4 step S.

---

## Q2. Do the 15 D19 RECONCILED comparisons carry over?

**Run receipts: no, never.**
- A new home means a new ledger, and a cross-repo ancestry order is impossible (`proof-receipt.sh:536-544`).
- §8.5.3 checks the manifest at `:commit` in the home clone (PROOF-POLICY:1180-1183).
- The digest's manifest lines contain paths (PROOF-POLICY:963-968), so a moved file is a new input set even when its bytes are identical.
- Invocations differ too. kyq uses `coqc -R . KyqProofs KyqSpine.v && coqchk -o …` (`grade-receipt.sh:147`). mathesis uses `coqc FILE.v` and `coqchk -silent -o -Q . ""` (`scripts/check-proofs.sh:86, 205`). kyq's Agda uses `--no-libraries` (`grade-receipt.sh:146`); mathesis's has no such flag (`check-proofs.sh:85`).
- The toolchain *is* the same: Guix commit `8edb9da7…` in both kyq `verification/proofs/channels.scm:17` and mathesis `build/channels.scm:19`, so Agda 2.7.0.1 and coqc 8.18.0.

**§2.2 RECONCILED state: not automatically.**
- Policy defines correspondence per theorem, "not on matching filenames" (PROOF-POLICY:413).
- The record must hold "exact proposition, assumptions, type/universe discipline, **source revision**, compiler/library versions, **invocation and observed result**" (:414-417).
- A leg counts only when "the comparison was recorded" (:717-720), and the record lives in the *home* repository (:895-903, 906-907).
- kyq's records pin kyq revisions and lines. Field (d) is `a06ff204…` and `a33f2fe…`, with `KyqSpine.v` sha256 `7f542370…` (`PROOF-STATUS.adoc:356-364`), and the records cite `KyqOrder.agda:75` and `KyqSpine.v:38`.

**What policy says about statement identity across a rename: nothing explicit.**
- The only identity mechanisms are digest-based and intra-repo. Echoes (§8.5.2, PROOF-POLICY:1107-1166) relate commits of one repository's rewrite and witness by `inputs-sha256` or `tree-sha256`, and both are path-sensitive. kyq's register is keyed on the Agda name (`grade-receipt.sh:182-185`).
- So:
  - (i) **Byte-identical move** (keep module names `Kyq*`, same files). Fields (a), (b), (h) and (i) of each of the 15 records stay literally true. (d) to (g) and the file paths must be restated from mathesis runs.
  - (ii) **Module rename.** Every file's bytes change: the module headers, the imports, and the Rocq qualified names (from `KyqProofs.KyqSpine.x` to mathesis's logical path). No policy mechanism recognises "same modulo rename".
- **Recommended, and labelled the elegant arm (equivalence as identity):** carry the comparison through a **machine-checkable identity witness**. That is a committed, deterministic rename map plus a script showing that `apply(map, file@kyq a06ff20/a33f2fe) == file@mathesis <commit>` for every moved file, diff empty, failing loudly on any other difference. Record it in each restated mathesis §2.2 record as the justification that (a), (b), (h) and (i) are unchanged, and restate (d) to (g).
- A D19-admitted signer then checks the witness and the restated fields. They do not repeat the 15 comparisons. This is cheap and sound, and it is the same evidence level as the original: "by reading" plus a mechanised `Bridge.v` (PROOF-STATUS:290-310).
- Whether D19 (recorded in kyq; mathesis has no signer rule, `docs/status/PROOF-STATUS.adoc:102-129, 345`) binds the mathesis records, and whether a witness-based re-sign is enough: **owner question**. The signer cannot be session `01J4QvDfz1YU7QHUKxFJhUN6`, nor any subagent of it, including this workflow.

---

## Q3. How kyq "imports at a pinned commit", and what its receipt records

In every option kyq's own Agda run type-checks the imported mathesis modules under `--safe`. So under §1.1 the dependency is **checked, not assumed** (PROOF-POLICY:121-127). kyq records the cone (root `All.agda`, flags, 0 development postulates, library `hyperpolymath/mathesis`, version = commit, pin), **not** an `ASSUMED` row.
- `ASSUMED` would arise only if kyq postulated the generic lemmas and cited mathesis's grade. Reject that: it moves the generic theorems into kyq's trusted base, and `--safe` forbids postulates anyway.
- kyq's 35 grades do **not** inherit mathesis grades. They rest on kyq's own Agda run over the whole cone.

**Fail-loud work in every option:**
- `run-proofs.sh` treats a cone module with no local source as prover-supplied (`prover_modules`, `:117`) and requires the prover set to be exactly the four `Agda.Primitive` names (`:31, :55`). Imported modules would fail that check, which is good, but the runner must classify by include dir.
- If mathesis modules reach `Agda.Builtin.Char` or `String`, the trusted base grows. mathesis's already does (`grade-receipt.sh:103-111`).
- `-i <dir>` must be added. The invocation currently uses `--no-libraries` (`run-proofs.sh:257` shows the `-i` pattern).
- Negative controls that target generic theorems move with them (`agda/controls/{CanonRespNoWF,IsortUniqueNoDistinct,MalleableCheck,TvSoundValidity,UnsortedIsNF}.agda` import only generic modules). kyq's receipt records no `(control …)` today (0 occurrences).

### (a) Vendor into kyq plus a sha256 manifest against a pinned mathesis commit

- **Estate practice:** `standards/3-practice/vendoring/VENDORING.adoc:74-85, 87-108` describes `vendor/<component>/` plus a `sync_praxis.deed` holding the pin and per-file SHA-256. But its grammar is not built: "No vendoring receipts on any default branch yet" (`:38-41`), and slice 2 is open (`:149`).
- **What the receipt records:** vendored files *are* home files, so they go in kyq's `(inputs-manifest …)`, not in an `(import …)`. PROOF-POLICY:1004-1005 says imported files "are not files of the home repository". The binding to mathesis lives only in `sync_praxis.deed`, which neither the proof reader nor `check-proof-receipt.sh` reads.
  - Emitting an `(import …)` as well would also verify (the bytes are equal), but the run read the vendored copy, not a clone. That is a policy ambiguity; do not do it without a standards clarification.
  - The §1.1 cone record cites the sync receipt's pin.
- **Ratings.** Elegance: medium (a second copy of the theory and a second receipt family). Correctness: medium (provenance outside the proof receipt, so the mathesis catalogue cannot check it). Dependability: high (offline).

### (b) Fetch at pin in `grade-receipt.sh` / `run-proofs.sh` / CI (the policy-native route; recommended)

- **Mechanics:**
  - A kyq file holds `MATHESIS_COMMIT` (40 hex), on mathesis `main`.
  - `receipt_ensure_import` does `git fetch --depth 1 origin <sha>` into `target/receipt-imports/<sha>`, the same pattern kyq already uses for the standards files (`grade-receipt.sh:26-46`).
  - `receipt_imports agda C` lists `hyperpolymath/mathesis | <sha> | <dir> | verification/proofs/agda/…`.
  - `run-proofs.sh` passes `-i <dir>/verification/proofs/agda`.
  - CI caches by commit.
- **What the receipt records:** on the Agda leg's current receipt of each of the 35 claims, `(import :repository "hyperpolymath/mathesis" :commit "<40>" :inputs-sha256 "<64>" (file :path … :sha256 …) …)` (PROOF-POLICY:1007-1017). kyq's `(inputs-manifest …)` keeps only kyq files, **plus the file that holds the pin**, because "a repin changes the home `:inputs-sha256`" (:1023-1024), so `receipt_inputs agda` must list it.
  - `check-proof-receipt.sh --import hyperpolymath/mathesis=DIR` verifies each file at the pin (`:121-143`) and refuses a pin that is in the home clone (`:134-139`).
  - The ledger row gains field 11 (`proof-receipt.sh:130-134, 354-356`).
  - The §1.1 cone record names mathesis at `<sha>` and import digest `<64>`.
- **Ratings.** Elegance: high (it is exactly what the 2026-11-14 ruling and the shared tools built and tested, PROOF-POLICY:1103-1104). Correctness: high (the receipt binds files to a commit and sha256, and any consumer can recheck with git). Dependability: medium-high (needs network at `--check` and CI time; GitHub outage or a force-pushed mathesis gives an explicit exit 2 or refusal, never a silent pass).

### (c) git submodule

- **Mechanics:** the gitlink is the pin. The files are not blobs of the home tree, so they can be an `(import …)` with clone dir = the submodule worktree.
- **Snag:** the reference digest hashes blobs only (`proof-inputs-sha256.sh:56-61, 70`). A gitlink path in the home input set fails "not a file", so the "pin is a home input" rule (PROOF-POLICY:1023-1024) needs a duplicate pin in a hashed file, which risks drift. The estate also explicitly rejects "submodule roulette" (`VENDORING.adoc:143`).
- **Ratings.** Elegance: low. Correctness: medium. Dependability: medium (recursive checkout in CI and in local clones).

### (d) Guix channel or package

- **Mechanics:** mathesis would publish an Agda-library package or channel. kyq's `verification/proofs/manifest.scm` adds it, and Agda reads the store path.
- **What it does not cover:** the store path is not a git clone, so §8.5.3 import checks still need (b)'s clone. It adds a second digest (the nar hash) that must agree with the §8.5.1 import digest. It gains no grade: PWG-1 needs a digest-pinned checker image on `proof-checker-images.json`, and a Guix shell is not one (mathesis `ledger.jsonl` seq 6; PROOF-POLICY:757-766).
- **Ratings.** Elegance: medium-high as toolchain hygiene, but additive to (b), not a substitute. Correctness: as (b) when combined. Dependability: high once substitutes exist. It needs new mathesis packaging work.

**Recommendation: (b) now. (d) optionally later, on top of (b).** (b) is both the elegant default arm and the policy-native one, so there is no departure to report.

---

## Q4. Ordering: no silent grade drop, and main never contradicts itself

### Constraints

- kyq cannot pin a mathesis commit that is not on mathesis `main`. Squash merges rewrite PR commits (§8.5.2), so pin a main commit.
- If kyq withdraws the 58 before mathesis grades them, they become ungraded estate-wide: a silent drop of 15×PWG-2i and 43×PWG-3.
- If mathesis lands the 15 as `BRIDGE-PENDING`, it derives PWG-3 for them. kyq's withdrawal would then drop them from PWG-2i to PWG-3.
- A stale leg passes `--check` unless `RECEIPT_REQUIRE_CURRENT=1` (PROOF-POLICY:1098-1101). That setting exists only from standards `c5df5f99` (2026-12-25), which is later than both the kyq and mathesis pins. Without it, kyq's 35 can fall to ungraded mid-PR with only a stderr NOTE (`proof-receipt.sh:589-592`).
- Readers at `745fc74`, `b8b20d6` and HEAD derive the same grades for the current kyq receipt (I ran this). Generator rule changes on a pin bump are **not** tested here.

### Sequence (mathesis lands first)

**S (standards, can run in parallel, owner).** Raise a PROOF-POLICY §8.4/§8.5 amendment for what a receipt and status record say when a theorem changes home. One possible shape is a top-level `(relocated :claim … :to "OWNER/REPO" :claim-id … :commit … :receipt-sha256 …)` that the reader checks. Also an admission field `origin`. Do not invent it locally (doctrine 12 and 14). Until it lands, lineage is the prose and ledger record of Q1.

**M1 (mathesis PR).**
- Add the generic Agda modules and the Rocq file under `verification/proofs/`, gated in the MANIFESTs.
- Move or rename them with the identity-witness script of Q2, and move the matching negative controls.
- Add no claim pins yet. Gated modules without admission already have precedent: `Token*` is gated (`agda/MANIFEST`) and not admitted (README:74-75).
- (Dropped: a private repository cannot be listed in the census.)

**M2 (mathesis PR, after M1's `main` CI run).**
- Record the agda and rocq rows from that main run with `--record`.
- Extend `receipt_claims`, `AGDA_ROOTS` and `receipt_recorded_legs`.
- Write the restated §2.2 records for the 15. The signature follows the owner's answer, and the signer is not `01J4QvDfz1YU7QHUKxFJhUN6`.
- Add the admissions and `just theory-ledger` "admitted" entries, with the kyq provenance note.
- Following mathesis precedent (`ledger.jsonl` seq 5→6), the claim pins move to the main commit that holds the receipt in the next change, M3.
- **Exit check:** for each mapped id, the derived mathesis grade is at least kyq's grade at its pin (15 at PWG-2i, 43 at PWG-3). Do this with a small script over both readers' JSON. It fails loudly; a lower grade is allowed only with an explicit ledger note.

**Window.** From M3 to K1 the 58 are graded in both repos. That is not a contradiction if both say so:
- kyq PROOF-STATUS already says "until it is, every row stays here" (`:34-37`). Update it to name the mathesis commit.
- The mathesis ledger note names the pending kyq PR.

**K1 (kyq PR).**
- Bump the standards pin to at least `c5df5f99`, and set `RECEIPT_KEEP_LINEAGE_DETAIL=1` and `RECEIPT_REQUIRE_CURRENT=1`.
- Pin `MATHESIS_COMMIT` = the M3 main commit, and add the option-(b) hooks. Include the pin file in `receipt_inputs agda`.
- Fix the classification of imported modules and the trusted-base derivation in `run-proofs.sh`.
- Remove the generic modules, `KyqSpine.v` and the Rocq hooks and register. Doctrine 7 and 11 apply: this is a deletion by move, outward-facing, so get owner go-ahead.
- Reduce `THEOREMS` to 35, with the "Moved home (D13)" table and the §1.1 cone record.
- Record the new Agda run from the PR's CI. `REQUIRE_CURRENT` forces this, so the 35 never show stale on main. A PR-commit receipt still counts for PWG-3 (PROOF-POLICY:1165-1166). An echo after the squash is optional at these grades.
- Correct `D13-THEORY-SPLIT.adoc:199-203` to the real mechanism.

**K2 (optional).** Add the echo, and mark the D13 doc "move done".

### Admission and Lean

If the owner keeps the README procedure (Lean and Rocq before admission), M2 waits for 58 Lean and 43 more Rocq legs. Those should be built in mathesis, the theorems' new home, not in kyq, to avoid a second move. That is an owner question.

---

## Questions for the owner (for the caller's selector; not asked here)

1. **Admission timing.**
   - Elegant/long-term arm: admit the 58 at their derived grade with the missing Rocq and Lean legs recorded as owed (§8.4.1: a grade is not a discharge). This puts the theorems at their home now.
   - Alternative: follow mathesis README:24-25 and 66-67 literally, and admit only after Rocq and Lean re-proofs. This blocks the move until 58 Lean and 43 Rocq legs exist.
2. **D19 scope.** Does D19 bind the restated records in mathesis? Is a fresh signer who checks the mechanical identity witness plus the restated (d) to (g) enough (recommended), or must all 15 comparisons be redone?
3. **Module names in mathesis.**
   - Rename to neutral names with a rename-map witness (recommended, elegant: the shelf holds theory no single system owns).
   - Keep `Kyq*` byte-identical (simplest evidence carry, but the names mark one system's ownership).
4. **Import mechanism:** (b) fetch at pin through `receipt_imports` (recommended); or (a) vendor; (c) submodule; (d) Guix on top of (b).
5. **Relocation record:** raise a standards amendment (recommended) or accept prose and ledger lineage only.
