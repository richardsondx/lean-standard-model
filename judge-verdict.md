# Judge verdict, Physics in Lean 8, lean-standard-model, U4

- Version: judge-verdict-v01
- Date: 2026-11-29
- Run: handover-physics-in-lean-08-standard-model-2026-11-28
- Predicate: pred-sm-v01
- Judge: fresh-context judge agent (Muse Spark only, local only, $0 spent)
- Method: spec plus artifact plus evidence only. Generator and verifier reasoning was not used. Every Lean and file claim below was re-checked by the judge.

## Word meanings

- Pass means a check meets its bar.
- Fail means a check does not meet its bar.
- Done means a unit has a versioned file and its checks pass.
- Gap means work that remains.
- Fixed means a gap is done, tested, and re-checked in this run.
- Queued means a gap is recorded as the next job.
- Accepted means the user explicitly accepted a gap.

## Result

- Verdict: DONE.
- The Lean file compiles clean.
- The SHA256 and line count match the claims exactly.
- The file has 66 theorems, no sorry, no admit, no axiom declaration, and no sorryAx.
- The axiom split matches: 63 theorems use no axioms, 3 CKM theorems use propext only.
- The verifier passed 34 of 34 checks, and the judge re-checked the core claims itself.
- All 5 units pass.
- All 14 gaps in GAP-v01.md close as Fixed or Queued, with 0 Accepted.
- The Yang-Mills mass gap stays Queued and open, never proved.

## Evidence

- Lean file: lean/StandardModel.lean.
- Lean file lines, recomputed by the judge: 916, matches the claim.
- Lean file SHA256, recomputed by the judge: 3892afb77cdcce90c7a043d8b001186fe51f80a310b425f52c93ee7e9511fc64, matches the claim.
- Named theorems, counted by the judge: 66, matches the claim.
- The 29 named Standard Model theorems are all present as theorem declarations, 0 missing.
- The other 37 theorems are scalar helpers, totalling 66.
- All 15 defs are used at least twice each in theorems or examples, and all 7 structures are used.
- The file has 6 compiled examples.
- Import line 1 is `import Init` only, no Mathlib import.
- grep sorry: 0 lines.
- grep admit: 0 lines.
- grep axiom declarations: none.
- grep sorryAx in the file: none.
- Judge Lean run: `export PATH="$HOME/.elan/bin:$PATH"; lean lean/StandardModel.lean`, exit 0, wall 7 seconds, 66 lines of output, 0 sorryAx.
- Judge axiom output compared line for line with the check-log.md axiom block: 66 of 66 lines identical.
- Axiom counts from the judge run: 63 theorems depend on no axioms, 3 depend on `[propext]` only.
- The 3 propext theorems are `LeanSM.ckm_row_norm`, `LeanSM.ckm_rows_orthogonal`, and `LeanSM.ckm_entry_sq_le_one`.
- No Classical.choice, no Quot.sound, no sorryAx in the judge axiom output. Every theorem is inside the allowlist (propext, Classical.choice, Quot.sound, or fewer).
- Lean version in the judge run: 4.23.0, commit 50aaf682e9b74ab92880292a25c68baa1cc81c87, Release, matches the check log.
- Audit spot checks by the judge, from the saved audit-raw files: line counts match audit-v01.md for GaugeGroup-Basic (742), CKMMatrix-Basic (358), HiggsBoson-Potential (494), AnomalyCancellation-Basic (324), WicksTheorem (102), and GlimmJaffe-Axioms (145).
- SHA256 spot checks by the judge match audit-v01.md for GaugeGroup-Basic (570e779e...), CKMMatrix-Basic (2755101f...), and HiggsBoson-Potential (a9af61e7...).
- grep ElectroweakBreaking over audit-raw: no matches.
- The Lean file states at line 18 that it does not prove the Yang-Mills mass gap.
- Ladder: Step 2 holds exactly 8 distinct claims (Claims 1 to 8), Step 6 record is present.
- Ladder mtime 2026-11-29 05:40:32 UTC is before the Lean file (05:45:37), the audit (05:46:38), the gap file (05:57:27), and the final report (05:57:32).
- Final report mtime 2026-11-29 05:57:32 UTC is before this verdict, written 2026-11-29 about 05:58 UTC.
- Final report headings, in order: Word meanings, Result, Evidence, Units, Kit, Gaps, Cost and envelope, Next step.
- Kit checks run by the judge: launch exit 0, doctor exit 0, evidence exit 0 with SHA256, lines 916, theorems 66, sorry 0, admit 0.
- The workspace is not a git repository, so no push path exists.
- The only publish mention in the workspace is final-report.md line 100, a next step that needs approval, not an action taken.

## Units

- U1, ladder and approval: PASS. The ladder has 8 claims, a Step 6 record, and was filed before the audit, Lean file, gap file, and final report.
- U2, Lean pilot: PASS. Lean exits 0 in the judge run, no sorry, no admit, no axiom declaration, no sorryAx, and every axiom line is inside the allowlist.
- U3, verification: PASS. The verifier report records 34 of 34 checks passed, with its own Lean re-run and raw audit re-fetch, and the judge re-checked the core claims itself with matching results.
- U4, judge: PASS. This verdict rules DONE from the spec, the artifact, and the evidence only, in a fresh context.
- U5, gap file and final report: PASS. GAP-v01.md and final-report.md exist, the final report was written before this verdict, and it follows the fixed order Result, Evidence, Units, Kit, Gaps, Cost and envelope, Next step.

## Kit

- Physics in Lean Standard Model formalization kit, draft, kit/check.sh.
- The kit holds launch, doctor, drive, evidence, and cleanup.
- The judge ran launch, doctor, and evidence: all exit 0.
- The judge did not run drive or cleanup, because the judge Lean run already proves the compile, and cleanup deletes temp output.
- The kit is draft until the pilot proves it, and the pilot proves it in this run.

## Gaps

- A gap cannot become a pass. Lowering a bar never counts as success. No bar was lowered in this run.

| Gap | Status | Evidence |
| F1, Lean compile failure in negation helpers | Fixed | Run 1 exited 1, two one-line edits fixed it, run 2 exited 0, judge run exits 0 |
| F2, CKM path in Stage 1 was wrong | Fixed | Stage 1 path returns 404, real path Physlib/Particles/FlavorPhysics/CKMMatrix/Basic.lean returns 200, audit records both |
| G1, Mathlib integration | Queued | No Mathlib file exists for this floor, file uses standalone Lean core only |
| G2, Yang-Mills mass gap | Queued | Open Millennium problem, stated as open in the audit and the Lean file, nothing proved about it |
| G3, Electroweak symmetry breaking in Physlib | Queued | Physlib states the gauge group inclusion and the Higgs potential, proves no breaking theorem, this run proves the abstract breaking only |
| G4, Gauge boson masses in real QFT | Queued | W and Z mass relations proved in an abstract model only |
| G5, Yukawa masses in real QFT | Queued | Yukawa mass equals coupling times vacuum value in an abstract model only |
| G6, CKM unitarity as a full theorem | Queued | Row norms and row orthogonality proved in an abstract matrix only |
| G7, Renormalization | Queued | No renormalization result exists in this run |
| G8, Full Standard Model Lagrangian dynamics | Queued | No Lagrangian, no scattering, and no loop result exists in this run |
| G9, Kerr stability | Queued | This run proves nothing about Kerr stability |
| G10, Navier-Stokes proof claim | Queued | The claim stays contested, not proved, run 5 owns it |
| G11, Mathlib version | Queued | Baseline is Lean 4.23.0 and Mathlib v4.23.0, lean-geometry-pde uses v4.36.0, the version is not locked |
| G12, Units | Queued | The lean-units run owns physical units |

- Fixed: 2.
- Queued: 12.
- Accepted: 0.

## Cost and envelope

- Cost spent: $0.00.
- Cost cap: $2.00 hard.
- Model: Muse Spark only.
- Scope: Local only.
- Outward actions: None ran. No push, deploy, send, or publish.
- Fix cycles used: 1 of 5.
- Spawns used: 3 of 4, generator, verifier, and this judge, inside the cap.
- Envelope kept: yes.

## Next step

- Run 8 closes the 8 ranked gaps.
- Publish candidate on approval only: richardsondx/lean-standard-model with the hub updated, same pattern as run 1.
- Runs 2 and 6 still need a parent decision on their judge and envelope questions.

## Readability flags, final report

- Line 39, at most 20 words per sentence, one thought per sentence: the sentence has 26 words and lists 11 topics in one sentence. Split it into short lines.
- Line 62, active voice: "The kit is recorded in the field kit index" is passive voice. Name who recorded it, or drop the line.
- Line 21, simple tenses only: "The judge has not run yet" uses present perfect, not a simple tense. Use "The judge is pending" or a simple present form.
- Line 32, simple tenses only: "Lean file has no sorry and no admit" uses present perfect, not a simple tense. Use "Lean file shows no sorry and no admit" or a simple present form.
- No figurative language break found. "Floor" is a defined term in Stage 1.
- No slogan line found.
- The rest of the final report uses vertical lists, short lines, and result first.
- These flags are style notes. They do not change the verdict, because the predicate bars are the fixed order and the report existing before the judge, and both hold.

## What was actually run

- `sha256sum`, `wc -l`, theorem, sorry, admit, axiom declaration, sorryAx, and `#print axioms` greps on lean/StandardModel.lean.
- Full `lean lean/StandardModel.lean` by the judge, exit 0, wall 7 seconds, output saved to /tmp/judge-lean-out.txt and diffed line for line against the check-log.md axiom block, 66 of 66 lines identical.
- Named theorem presence check, 29 of 29, and def usage counts, all 15 defs used at least twice.
- Audit spot checks: line counts for 6 files and SHA256 for 3 files, all match audit-v01.md.
- `grep -rn ElectroweakBreaking audit-raw/*.lean`, no matches.
- `kit/check.sh` launch, doctor, and evidence, each exit 0.
- File mtime checks for the ladder, audit, Lean file, gap file, final report, verifier report, and budget ledger.
- The judge did not re-fetch all 17 Physlib files raw, and did not run kit drive or cleanup. The verifier did the full re-fetch, and the judge spot checks match it.

## Deviations and observations, not failures

- Wall time varies run to run: the judge Lean run took 7 seconds, against 32 to 147 seconds in the check log and 70 seconds in the verifier report. Wall time is not a claimed exact value.
- The first judge exec call tried `/usr/bin/time -v`, which does not exist here, exit 127, and Lean never ran in that call. The judge re-ran Lean with plain date timing, exit 0. No result rests on the failed call.
- The ladder mtime is about 10 seconds after stage1-package-v01.md and stage2-manifest-v01.md, but still before the audit, Lean file, gap file, and final report, as the manifest requires.
- The final report says spawns used 2 of 4, and the budget ledger says 3 of 4. Both are right at their write times: the final report was written before this judge spawned, and the ledger counts this judge.
- The final report line 62 says the kit is recorded in the field kit index. No field kit index file exists in this workspace, so the judge could not verify that line from this workspace alone.
- The budget ledger time section now lists U2 and U3 as done, which fixes the staleness the verifier noted.
