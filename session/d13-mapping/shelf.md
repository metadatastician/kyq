# D13 / shelf: how a theorem enters and is graded on the mathesis theory shelf

> Working map of 2026-12-26, kept as it was read then, apart from removing a private repository's name and details. Where it differs from `design.md` or `critiques.md` (2026-12-28), those two are right.

Ground: mathesis `857b8b5` (I ran `git fetch --unshallow`, as the task allowed; nothing else in the repos was changed). Standards were read at the commit mathesis pins, `metadatastician/standards@b8b20d6`, cloned sparse to `/tmp/claude-0/s/136293569750/scratchpad/d13/shelf/std-pin`. The `deed_lint.js` and `proof-receipt.sh` digests match the pins. Every "ran" below was executed with bun 1.x. Every "read" is from source only.

## 0. Findings that block or shape D13 (most severe first)

1. **mathesis `main` is red right now, and the receipt cannot heal itself.**
   - What I ran:
     - `bash scripts/grade-receipt.sh --check` at 857b8b5 fails with `ERROR: the receipt does not match the tree and the ledgers` (log: `.../d13/shelf/receipt-check.log`).
     - The Proof Policy Gate on main (run 51875260162, job 160381690837) fails at the same place: "Golden path (just check)". Its log has the same ERROR at line 9261 of `.../d13/shelf/ci-857b8b5.log`. All three proof lanes in that run passed.
   - Cause: #164 (3eb3cc9) added Token*.v and Token*.lean to the Rocq and Lean MANIFESTs.
     - The Rocq and Lean input sets are "every gated file" (`scripts/grade-receipt.sh:133-134`), so the current rows of run 44190913019 are now derived `stale` (PROOF-POLICY:1009).
     - Regenerated, all five claims drop from PWG-2ii to PWG-3.
   - Why it deadlocks:
     - The step that emits ledger rows runs only on `success()` (`.github/workflows/agda-proof-policy.yml:160`).
     - A red golden path therefore never yields rows, and `--record` needs those rows.
   - The way out, which I verified on a scratch copy (`.../d13/shelf/mcopy`): `grade-receipt.sh --write` writes an honest receipt in which all five claims are PWG-3. `--check` then passes: the git checks of §8.5.3 hold, the reader accepts it, and the negative control passes.
   - Consequence for D13: any new theorem family added to the Rocq or Lean MANIFEST stales **every** claim's Rocq and Lean legs again, until one green run on main is recorded (`proof-receipt.sh:162`, "A current run checks every claim with its leg").
2. **The private sibling cannot be named as a dependant.**
   - It is private, and also absent from `docs/atlas/census/repos.jsonl`; kyq is listed public at line 422.
   - `validateAdmissions` refuses a non-public or unlisted dependant (`scripts/registry/theory.mjs:48`).
   - So the "Faithful≈ → the sibling's deed" dependant in kyq's D13-THEORY-SPLIT.adoc:36-41 fails condition 3 as gated. Usable dependants today are:
     - `metadatastician/standards` (D306, `3-practice/JSON-POLICY.adoc`);
     - `metadatastician/kyq` (the TV gate).
   - Each admission has exactly **one** dependant object, `{repository, path, rule}`, closed fields (`theory.mjs:19,45-49`).
3. **A claim with only a Rocq leg (PWG-2i) is refused by mathesis's own hook.**
   - `receipt_recorded_legs` counts a claim as recorded only when its PROOF-STATUS section has two "correspondence `RECONCILED`" rows, or the sentence "Rocq and Lean legs are `RECONCILED`" (`scripts/grade-receipt.sh:155-168`).
   - The generator counts a claim if *either* leg is RECONCILED (`proof-receipt.sh:929-939`).
   - Scratch probe: I added a claim `THY-9` with Rocq RECONCILED and Lean `unavailable`, plus a section with one such row. Result: `ERROR: claims with a RECONCILED leg differ from the legs record`.
   - kyq's 15 PWG-2i theorems therefore cannot enter without first changing `grade-receipt.sh`'s hook.
   - Lean covers 0 of 58 (kyq D13-THEORY-SPLIT.adoc:191-194).
4. **The admission gate does not check legs; the README does.**
   - README:24-25 and step 1 at :66 say a shelf theorem is proved in Agda and re-proved in Rocq *and* Lean.
   - `validateAdmissions` checks no grade, and the ledger accepts `ungraded`. THY-1 stayed admitted while `ungraded` (ledger.jsonl seq 2 and 5).
   - Entering with PWG-3 or PWG-2i is therefore gate-legal but against the written procedure. It is the owner's call whether the README rule or the gate governs.
5. **Only a home theorem may carry a shelf.**
   - `"shelf"` is allowed only when `repo === hyperpolymath/mathesis` (`claims-registry.mjs:164-167`; `theory.mjs:14,17`).
   - A pin to kyq's receipt with `"shelf":"theory"` is refused. Admission means the Agda, Rocq and Lean sources and the receipt live in mathesis.
   - The anchor's divergent invariant says mathesis does not *copy* proofs (`mathesis_chora.deed:563`). So D13 is a **move** of home, not a copy:
     - kyq imports the generic part with `(import …)` (PROOF-POLICY:942-965);
     - the kyq rows become `superseded` with a reason.
   - The anchor's `:owns` line needs widening: "The theory theorems whose home is Mathesis (THY-1)" at `mathesis_chora.deed:357`.
6. **Claim ids must match `[A-Z]+-[0-9]+`.**
   - `status_sections` extracts ids from `=== ` headings with that regex, ranges written "X-n to X-m" (`grade-receipt.sh:141-160`).
   - Agda names such as `canon-measure` cannot be claim ids. Use THY-2… (or another uppercase prefix).
   - One claim may list many Agda names (APP-4 lists 9; `claims.jsonl:22`). Grouping the 58 theorems into fewer claims changes the census denominator, which is an owner decision.
7. **PROOF-STATUS is stale.**
   - It says the token-lattice theorems are "Not yet stated in a prover" (`docs/status/PROOF-STATUS.adoc:21-24`).
   - In fact 7 Token modules are gated in all three MANIFESTs (agda MANIFEST:14-19; coq:6-11; lean4:6-11).
   - They have no claim pin, no admission and no receipt claim (`grade-receipt.sh:65` lists only THY-1 and APP-1 to APP-4).
8. **Two naming points.**
   - README:15 links PROOF-POLICY at `metadatastician/standards`, the repository the reader and CI pin (`claims-registry.mjs:79-84`; workflow:129,132). `gh` refused `hyperpolymath/standards` in this session, so I could not check whether it redirects.
   - kyq module names (`KyqCodec`, `KyqModel`, …) name one system. Condition 1 says a statement naming a type, function or wire format of one repository is engineering (PROOF-POLICY:89-91; README:14-18). Renaming the generic modules is a boundary decision for the owner, not one taken here.

## 1. The admission rule (docs/theory/README.adoc)

- Conditions, all three required (README:12-22):
  1. **Theory** by PROOF-POLICY §1: it would be true of any implementation, and names no type, function or wire format of one repository (also PROOF-POLICY:89-91).
  2. **No single system owns it.**
  3. **An estate rule, vocabulary or interface depends on it,** and the record names that dependant.
- Proof obligation: Agda, re-checked in Rocq and Lean, with a receipt in `verification/receipts/` (README:24-25). The claim pin carries `"shelf":"theory"` (README:26). The applied shelf needs no admission (README:27-29).
- Procedure (README:64-72):
  1. Prove in Agda, Rocq and Lean.
  2. Add the legs to the receipt from observed runs.
  3. Pin the claim.
  4. Write the admission.
  5. Run `bun scripts/registry/claims-registry.mjs build`.
  6. Run `just theory-ledger "note"`, then `just check`.
- Gate summary (README:58-62): `just registry-check` fails on any of these:
  - a stale index;
  - a home theorem without an admission;
  - an admission with no dependant, a non-public dependant repository, or no claim pin;
  - a ledger that is behind the current state;
  - a ledger whose copy on main is not a prefix of this one.

## 2. Records and schemas

**`docs/theory/admissions.jsonl`**
- Closed fields `id, admitted, theory, owner, dependant{repository, path, rule}` (`theory.mjs:18-19`).
- Checks (`theory.mjs:31-52`):
  - `id` matches one theory-shelf pin (:39), with no duplicates (:40);
  - `admitted` is a YYYY-MM-DD date (:42);
  - `theory` and `owner` are non-empty text (:43-44);
  - the dependant repository is public in repos.jsonl (:48);
  - the dependant has a non-empty path and rule (:49);
  - every theory pin has an admission (:51).
- No grade field.
- The one record (line 1): THY-1, admitted 2026-11-11, dependant `metadatastician/standards` `docs/UPSTREAM-DEPENDENCY-WATCH.adoc` with the rule "Run cargo tree --target all …".
- Hand-authored lines must be JCS-canonical (D306; `just ijson-check`, Justfile:170-171). The existing record's keys are sorted.

**`docs/atlas/claims/claims.jsonl`** (232 rows; 5 home rows: THY-1 is `theory`, APP-1 to APP-4 are `applied`)
- Closed fields `id, repo, claim, kind, statement, status_doc, agda{module, names}, shelf, source_commit, receipt{path, sha256}` (`claims-registry.mjs:67-70`).
- Rules (`claims-registry.mjs:143-177`):
  - `id` = `repo#claim`, with the claim matching `/^[-\w.]+$/`;
  - `kind` is one of theorem, engineering, demonstration, assumption;
  - a theorem names its Agda module and names;
  - `source_commit` is 40 hex;
  - the receipt digest is 64 hex;
  - the repo is public in the census (:173).
- THY-1 pin (line 18): `agda.module` `FeatureReachability`, names `Cargo.absent-under-all-features`, `Monotone.reach-mono`; receipt `verification/receipts/theory_praxis.deed`, sha256 `e57efc68…`; `source_commit` `10f9f46…`; `status_doc` `docs/status/PROOF-STATUS.adoc`.
- The receipt is fetched from `raw.githubusercontent.com/<repo>/<source_commit>/<path>` and digest-checked (`claims-registry.mjs:241-253`). The pinned commit must therefore already hold that receipt on GitHub. Precedent in the ledger: first the receipt PR, then a pin-move PR (ledger seq 2→3, 5→6).

**`docs/theory/ledger.jsonl`** (6 entries)
- Fields `seq, date, event{admitted|changed|withdrawn}, id, pwg, receipt{commit, path, sha256}, admission_sha256, changes, note` (`theory-ledger.mjs:26-28`).
- `seq` runs 1..n with no gap. `admission_sha256` = sha256 of the admission's JCS (:53-57).
- One writer: `just theory-ledger note=…` (Justfile:809-810), which calls `claims-registry.mjs ledger` (:483-495). It needs MATHESIS_STANDARDS and network, because the grade is derived live.
- Offline verify: `bun scripts/registry/theory-ledger.mjs verify`. Ran: PASS. It is also the `must` contractile `theory-ledger-current` (`.machine_readable/contractiles/must/must.ncl:289-294`).
- Append-only against `main` over HTTPS (`claims-registry.mjs:53-59,508`; `theory-ledger.mjs:147-152`).

**Generated index `docs/theory/generated/index.adoc`**
- Rendered by `renderTheoryIndex` (`theory.mjs:59-90`) inside `claims-registry.mjs build` (:497-501).
- It shares one build with `docs/atlas/generated/registry.adoc` and `bridges.adoc`. `check` refuses any stale view (:503-506).
- Ran `claims-registry.mjs check` with the pinned standards: PASS (232 claims, 1 admission, 6 ledger entries).

**Grade derivation**
- `derive` (`claims-registry.mjs:217-237`) uses the pinned reader `deed_lint.js` `readProofReceipt` (READER at :79-84).
- The digests of the reader, the checker-image list, the checker, the digest script and the generator are pinned (:89-121).
- A PWG-1 additionally needs the §8.5.3 git checker against fresh clones (:266-271,326-370); otherwise it is catalogued as PWG-2ii.

## 3. The receipt: `verification/receipts/theory_praxis.deed` and its generator

- Generated by `scripts/grade-receipt.sh`. It sources the shared generator `$MATHESIS_STANDARDS/scripts/proof-receipt.sh` (pinned sha `b5b34b9d…`, `claims-registry.mjs:99-102`) at `grade-receipt.sh:170-172`.
- It reads the run ledger `verification/receipts/theory_runs.ledger` (28 lines, append-only; header lines 1-16).
- Modes:
  - `--check` (`just receipt-check`, Justfile:796-797);
  - `--write`;
  - `--run-row`;
  - `--emit-run`;
  - `--record ROWS` (`just receipt-record`, Justfile:803-804).
- Mathesis hooks, all of which a new family touches:
  - `AGDA_ROOTS` (`grade-receipt.sh:59`): the Agda input set is the first-party cone of these roots (:132). Add the new roots.
  - `receipt_claims` (:63-68): a hard-coded id list, one row each `id|token|kind|rocq route|rocq state|lean route|lean state|rocq reason|lean reason`.
  - `receipt_run_scope` (:72-78): older runs must be scoped to the claims they checked. Once new claims exist, runs 43498592499 and 44190913019 must be scoped to THY-1 and APP-1 to APP-4, or a new claim's lineage would name runs that never checked it (`proof-receipt.sh:156-162`).
  - `receipt_header` (:82-101): prose names "THY-1 and APP-1 to APP-4" and the trusted base.
  - `receipt_trusted_base` (:103-111): the six Agda prover postulates. kyq's prelude binds its own `BUILTIN EQUALITY` and `NATURAL` and imports no `Agda.Builtin` (KyqPrelude.agda:4-15,70), so it adds nothing beyond `Agda.Primitive`. Check `agda --dependency-graph` anyway.
  - `receipt_inputs`: Rocq is every gated file, Lean every gated file plus `lean-toolchain` (:127-137).
  - `status_sections`, `receipt_status_ids` and `receipt_recorded_legs` (:141-168) read PROOF-STATUS (see finding 3).
- `RECEIPT_KEEP_LINEAGE_DETAIL=1` (:51).
- Current state: `:source-commit 8c55804…`, legs agda, rocq and lean all from run 44190913019. No `:image`, so the reader derives PWG-2ii and not PWG-1 (standards#1625; deed header :10-12).
- Cross-repo imports: an optional `receipt_imports P C` hook (`proof-receipt.sh:148-153`). The form is `(import :repository :commit :inputs-sha256 (file …))` (PROOF-POLICY:942-965). Mathesis does not need it if the generic sources move into mathesis. kyq needs it to import mathesis.

## 4. Proof layout, MANIFESTs and conventions

- The gate is `scripts/check-proofs.sh <agda|coq|lean4|idris2>` (`build/just/proofs.just:21-35`).
- MANIFEST line: `<source-root>|<module>|gated|quarantine|<note>` (`check-proofs.sh:33-45`).
  - A file on disk that is not listed is a FAIL (:388-403).
  - A stale entry is a FAIL (:404-408).
  - A missing toolchain is a FAIL (:296-307).
- **Agda** (source root `verification/proofs/agda`, flat top-level modules plus `Applied.*`):
  - Invocation: `agda --safe --without-K --cubical-compatible` (`check-proofs.sh:85,154`; PROOF-POLICY §2.1:325). No `--no-libraries`. kyq adds `--no-libraries` (kyq `run-proofs.sh:41`). Harmless here, because the Guix shell has no agda-stdlib (`manifest.scm:20-22`).
  - Every file starts `{-# OPTIONS --safe --without-K --cubical-compatible #-}`. Imports are Agda.Builtin only; no stdlib (MANIFEST notes :4-19).
  - Audit: the first-party cone from `--dependency-graph` goes through `scan-postulates.sh` (:152-170).
  - There is no `All.agda` aggregator; each module has its own MANIFEST line. kyq uses an `All.agda` with coverage.
  - Caution: a module whose cone reaches both kyq's self-bound `BUILTIN NATURAL` and `Agda.Builtin.Nat` (TokenLattice) would clash.
- **Rocq** (`verification/proofs/coq`):
  - `coqc` from the source root, in MANIFEST order. Later files import earlier ones (MANIFEST:7-11).
  - Audit: `Print Assumptions` on every Theorem, Lemma, …, Definition, Fixpoint must say "Closed under the global context", *and* `coqchk -o` must report `<none>` for each list and a predicative Set (:171-230).
  - Prelude and stdlib only (Lia is used in Cohort.v).
- **Lean** (`verification/proofs/lean4`, `lean-toolchain` = `leanprover/lean4:v4.29.0`):
  - `lean <file>`: one file, no lake, no `.olean`. A leg must restate what it uses from other files ("the gate builds no .olean to import", lean4 MANIFEST:7-11). Core only, no Mathlib (PROOF-POLICY:307).
  - Audit: `collectAxioms` on every theorem and def with a source range, and no declared `axiom` (:231-267).
  - Lean MANIFEST:3 still says "Lean 4.15.0", a stale comment.
- Every leg's file header names its Agda source of truth and its correspondence choices (e.g. `coq/TokenMonotone.v:4-20`, `lean4/TokenMonotone.lean:5-20`).

## 5. Toolchain pins (Guix)

- `build/channels.scm:15-24`: guix `8edb9da7052607f17f09007933275b43978fcf9d`, which gives Agda 2.7.0.1, Rocq 8.18.0 and Lean 4.29.0 (:8-12).
  - kyq pins the same commit (`kyq verification/proofs/channels.scm`), so the toolchains agree.
- `build/manifest.scm:13-24` lists agda, coq and lean4 (:22), plus jq, just, ruby-asciidoctor, … No bun. No agda-stdlib (:20-21).
- CI asserts the exact versions (`agda-proof-policy.yml:29-31,69-77`).

## 6. Bun, not Node

- The anchor forbids Node.js and npm (`mathesis_chora.deed:365-366`) and allows "JavaScript on Bun".
- Every recipe calls `bun scripts/registry/…` (Justfile:770-787,809-810); `grade-receipt.sh:37,39` uses bun too.
- There is no `package.json`. The scripts use `node:` builtins under Bun.
- CI installs Bun 1.4.4 from a checksum-pinned release zip, outside Guix (`agda-proof-policy.yml:34-35,105-118`).

## 7. Gates a new theory family must pass

- `just check` = `check-views site-check check-proofs receipt-check` (Justfile:710).
  - `check-views` (:715) = `catalogue-check census-test atlas-check registry-check applied-check ultraplan-check adr-check repo-files-test claims-check`.
  - `registry-check` (:784-787) = `claims-registry.mjs check` + `theory-ledger.mjs verify` + `bun test tests/registry/`.
  - `check-proofs` (:720) = the agda, coq and lean4 gates.
  - `receipt-check` (:796-797) = `grade-receipt.sh --check`, which runs:
    - the claim-id and legs-record checks;
    - the regenerate-and-diff;
    - the §8.5.3 git checks (needs origin/main with history);
    - the pinned reader plus a negative control.
- CI Proof Policy Gate, `.github/workflows/agda-proof-policy.yml`, on every PR and push to main with no path filter:
  - the three lanes, each followed by `tests/proofs/gate_controls_test.sh` (:79-98);
  - the pinned standards checkout (:123-133);
  - `just check` plus `tests/golden/check_controls_test.sh` (:135-147);
  - on main only, emitting the ledger rows (:159-194).
- `proven-tests.yml:81-101` also builds an isolated registry preview.
- `just ijson-check` holds the JCS form of the hand-written JSONL.

## 8. Every file a new theorem family touches (in mathesis)

1. `verification/proofs/agda/<Module>.agda` and a line in `verification/proofs/agda/MANIFEST`.
2. `verification/proofs/coq/<Module>.v` and a line in `coq/MANIFEST`, placed after the files it imports.
3. `verification/proofs/lean4/<Module>.lean`, a self-contained restatement, and a line in `lean4/MANIFEST`.
4. `docs/status/PROOF-STATUS.adoc`:
   - a `=== THY-n[ to THY-m]: …` section per claim group, with the leg rows in the form `status_sections` parses;
   - the summary table and the overall count.
5. `scripts/grade-receipt.sh`: `AGDA_ROOTS`, `receipt_claims`, `receipt_run_scope`, the header, the trusted base if it changes, and the legs-record hook (finding 3).
6. `verification/receipts/theory_praxis.deed`, via `--write`, then `--record`.
7. `verification/receipts/theory_runs.ledger`, via `--record` of a green main run's rows.
8. `docs/atlas/claims/claims.jsonl`: one pin per claim, `"shelf":"theory"`, at the main commit that holds the receipt.
9. `docs/theory/admissions.jsonl`: one record per claim.
10. `docs/theory/generated/index.adoc`, `docs/atlas/generated/registry.adoc` and `bridges.adoc`, via `claims-registry.mjs build`.
11. `docs/theory/ledger.jsonl`, via `just theory-ledger "…"`.
12. `docs/atlas/census/repos.jsonl`, only if a dependant repository is missing. It is an input refreshed from the GitHub listing (`scripts/census/run-census.sh:6-12`). The private sibling would also need to be public.
13. Prose:
    - `docs/theory/README.adoc:74-75` (next candidates);
    - `mathesis_chora.deed:357` (anchor `:owns`). If CLAUDE.md is generated from that field, run `just claude-md` / `validate-claude-md`.
    - Optionally `docs/ultraplan/tree.jsonl` (the `theory-shelf` node) and `docs/status/ROADMAP.adoc`.

## 9. Order this implies (from the mechanics above)

- **PR-0.** Heal main: `grade-receipt.sh --write`. All five claims become PWG-3, their Rocq and Lean legs derived stale; the claim pins stay at 10f9f46, so the registry still shows PWG-2ii.
  - Then a green main run, then `--record` its rows.
  - This also records the Token runs.
- **PR-A.** Proofs, MANIFESTs, PROOF-STATUS and grade-receipt.sh hooks, with `--write`.
- **Then.** A green main run, then **PR-B**: `just receipt-record ROWS`.
- **PR-C.** Pins at PR-B's main commit, the admissions, `claims-registry.mjs build`, `just theory-ledger "…"`, and `just check`.
- **kyq side (separate).** `receipt_imports` of mathesis at the pinned commit, and the generic rows marked `superseded`.
