# Final report, Physics in Lean 8, lean-standard-model

- Version: final-report-v02
- Date: 2026-11-28
- Run: handover-physics-in-lean-08-standard-model-2026-11-28
- Predicate: pred-sm-v01
- Note: v02 rewrites v01 for readability only. Substance is unchanged. The judge ruled DONE on v01.

## Word meanings

- Pass means a check meets its bar.
- Fail means a check does not meet its bar.
- Done means a unit has a versioned file and its checks pass.
- Gap means work that remains.

## Result

- The run built the Standard Model floor in standalone Lean core.
- The verifier passed all 34 checks.
- The judge ruled DONE.
- Units U1, U2, U3, U4, and U5 are DONE.
- The run is Tier 1.
- It proves real theorems in an abstract model.
- It does not touch the QFT bottleneck.

## Evidence

- Lean file: lean/StandardModel.lean.
- Lean file lines: 916.
- Lean file SHA256: 3892afb77cdcce90c7a043d8b001186fe51f80a310b425f52c93ee7e9511fc64.
- Lean exits 0.
- Lean file has no sorry and no admit.
- Named theorems: 66.
- Theorems with no axioms: 63.
- Theorems with propext only: 3.
- The 3 propext theorems are the CKM theorems.
- Standard Model theorems: 29.
- Scalar helper theorems: 37.
- The 29 cover these topics:
- gauge factors
- anomaly cancellation
- Higgs potential
- vacuum value
- Higgs mass
- W mass
- Z mass
- photon masslessness
- weak mixing
- Yukawa mass
- CKM rows
- Verifier re-ran Lean itself: exit 0, wall 70 seconds.
- Verifier recomputed the SHA256 and line count: both match.
- Verifier re-fetched all 17 Physlib files raw: line counts, SHA256 values, and declaration counts all match.
- Verifier confirmed the CKM path correction: real path returns 200, Stage 1 path returns 404.
- Verifier confirmed all 6 Mathlib paths return 404.
- Verifier found no ElectroweakBreaking identifier in any fetched file.
- Kit doctor, drive, evidence, and cleanup all exit 0.
- Ladder has exactly 8 claims, with a Step 6 record.
- Audit names the repo owner and both fetch bases.
- Judge re-ran Lean itself: exit 0, wall 7 seconds.
- Judge confirmed the SHA256, line count, and axiom sets.

## Units

- U1, ladder and approval: DONE.
- U2, Lean pilot: DONE.
- U3, verification: DONE.
- U4, judge: DONE.
- U5, gap file and final report: DONE.

## Kit

- Physics in Lean Standard Model formalization kit, draft, workspace/handover-physics-in-lean-08-standard-model-2026-11-28/kit/.
- The kit holds check.sh with launch, doctor, drive, evidence, and cleanup.
- The coordinator recorded the kit in the field kit index.

## Gaps

- Fixed: 2.
- F1, Lean compile failure: Fixed, two one-line edits.
- F2, CKM path was wrong: Fixed, real path recorded.
- Queued: 12.
- G1, Mathlib integration: Queued.
- G2, Yang-Mills mass gap: Queued, open Millennium problem.
- G3, Electroweak breaking in Physlib: Queued.
- G4, Gauge boson masses in real QFT: Queued.
- G5, Yukawa masses in real QFT: Queued.
- G6, CKM unitarity as a full theorem: Queued.
- G7, Renormalization: Queued.
- G8, Full Standard Model Lagrangian dynamics: Queued.
- G9, Kerr stability: Queued.
- G10, Navier-Stokes proof claim: Queued, run 5 owns it.
- G11, Mathlib version: Queued.
- G12, Units: Queued, lean-units run owns it.
- Accepted: 0.
- Full text: GAP-v01.md.

## Cost and envelope

- Cost spent: $0.00.
- Cost cap: $2.00.
- Model: Muse Spark only.
- Scope: Local only.
- Outward actions: None ran.
- Fix cycles used: 1 of 5.
- Spawns used: 3 of 4.
- Envelope kept: yes.

## Next step

- Run 8 closes the 8 ranked gaps.
- Publish candidate on approval: richardsondx/lean-standard-model with the hub updated, same pattern as run 1.
- Runs 2 and 6 still need a parent decision on their judge and envelope questions.
