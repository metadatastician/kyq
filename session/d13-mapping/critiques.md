# D13 move design: the two critiques (2026-12-28)

The two critiques of `design.md` planned with the design never finished, and no brief for them was saved. They were done again here from scratch: one on whether the design is **true**, one on whether it would **work**. One session did both, so they are not independent of each other. `design.md` is corrected to match. Nothing has been moved.

**How.** The design was run in scratch copies, with Agda 2.7.0.1 and Rocq 8.18.0, on kyq `9a04977`, mathesis `4c3076c`, and standards `b8b20d66`, `745fc744`, `c5df5f99` and `4fb583bb`. The provers are the nixpkgs builds of the pinned versions, not the Guix ones. The ledger rows were stand-ins, so the grades show what the tools derive, not evidence for any theorem.

## Findings

| # | Critique | Severity | Finding | Correction |
|---|---|---|---|---|
| C1 | works | blocks M1 | `KyqSpine.v` moved unchanged **fails** mathesis's Rocq gate: "62 of 47 declaration(s) closed under the global context". The gate adds its own `Print Assumptions` for 47 declarations and the file prints 15 more. | Drop the file's last 15 lines. The gate then passes. Every statement, proof and line number stays. |
| C2 | works | blocks M1 and M2 | Adding `CodecModel` to `AGDA_ROOTS` in M1 makes THY-1 and APP-1 to APP-4 **ungraded**, not "still PWG-3". Three registry tests fail, so `just check` is red and `main` emits no ledger rows, which M2 needs. | Change `AGDA_ROOTS` in M2. M1 then keeps PWG-3 and all 114 registry tests pass. In M2 the Agda row that main printed is refused, and must be printed again on the M2 tree for the same run and commit. |
| C3 | works | breaks M2 | `tests/registry/json-receipt.test.mjs:121` expects 5 claims; M2 makes 17. | M2 updates the number. With only that failing, 113 of 114 passed. |
| C4 | works | blocks K1b | The design left open what the generator does with kyq's leftover Rocq row. An empty input hook dies ("the rocq leg has no inputs"), and one that names the deleted file dies too. The hook that works leaves the row stale, and then `RECEIPT_REQUIRE_CURRENT=1`, which K1a wanted, refuses the receipt for ever. Also, three controls that stay in kyq fail for the wrong reason, because they import `KyqPrelude`; and `run-proofs.sh rocq` should exit 3 (OPEN), not 1. | A pin-file hook now, `REQUIRE_CURRENT` left unset, a guard that refuses a drop of any of the 35, and an upstream fix (step S2). The controls take the rename map. |
| C5 | true | out of date | "mathesis `main` is red" was true at `857b8b5`. #176 and #177 repaired it, and `receipt-check` passes at `4c3076c`. | PR-0 is marked done. |
| C6 | works | avoidable | M1 edited the workflow and `check-proofs.sh`. mathesis #176 records that its workflow change needed the owner's approval label. | Not needed: `--no-libraries` is dropped, the control runner is called from an existing test script, and the identity check is run by hand and by the signer. |
| C7 | true | overclaim | Six of the 12 claim statements say more than is proved. THY-8 left out that the check must be complete; THY-9 and THY-12 left out their hypotheses; THY-10 spoke of every one-argument check, but only the normal-form check is covered; THY-5 and THY-13 turned "can fail" into "always fails". | Restated, with THY-4, 6 and 7 made more exact. |
| C8 | works | gap | kyq's scans for postulates and pragmas read only kyq's own files, so the imported modules would escape them. | K1b scans the imported cone too. |

## What held up

| Check | Result |
|---|---|
| 7 renamed Agda files in mathesis's Agda gate | pass; no postulate; cone is `Agda.Primitive` and the 7 modules |
| 7 moved controls | 7 of 7 refused with the expected message |
| 58 qualified claim names | 58 of 58 resolve in Agda; with the residual 35 they are kyq's 93 |
| kyq's residual `KyqMeasure` and `KyqProfile` on the moved modules | type-check |
| M2 receipt, generator and pinned reader | 5 claims PWG-2ii, 6 PWG-2i, 6 PWG-3, as designed; mathesis's old hook refuses the six, as `shelf.md` said |
| K1a standards bump | kyq's 93 grades unchanged |
| K1b receipt with imports from a shallow clone at the pin | 35 of 35 PWG-3; a changed imported file is refused |
| 12 pins and admissions in mathesis's validators | accepted; an unlisted dependant is refused |

## Not checked

- Lean, the pinned Guix shell, and CI on either repository.
- `just check` as a whole in mathesis. Its Agda and Rocq gates, the receipt check and the registry tests were run one by one.
- The rename witness as a real check. The scratch files were made with the same map, so they match by construction.
- `check-d13-identity.sh`, `check-d13-moved-home.sh`, `spine_controls_test.sh` and the changed `run-proofs.sh`: none is written yet.
- The §2.2 comparisons. This session signs nothing.
- The final wording of the admission texts.
