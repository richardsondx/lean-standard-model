# Gap file, Physics in Lean 8, lean-standard-model

- Version: GAP-v01
- Date: 2026-11-28
- Run: handover-physics-in-lean-08-standard-model-2026-11-28
- Predicate: pred-sm-v01

## Word meanings

- Fixed means a gap is done, tested, and re-checked in this run.
- Queued means a gap is recorded as the next job.
- Accepted means the user explicitly accepted a gap.

## Fixed gaps

- F1, Lean compile failure in negation helpers: Fixed. Run 1 exited 1 with two errors in neg_neg_of_pos and neg_pos_of_neg. Two one-line edits fixed both. Run 2 exited 0.
- F2, CKM path in Stage 1 was wrong: Fixed. The path Physlib/Particles/StandardModel/FlavorPhysics/CKMMatrix/Basic.lean returns 404. The real path is Physlib/Particles/FlavorPhysics/CKMMatrix/Basic.lean. The audit records both.

## Queued gaps

- G1, Mathlib integration: Queued. No Mathlib file exists for this floor. The file uses standalone Lean core only.
- G2, Yang-Mills mass gap: Queued. The mass gap is an open Millennium problem. This run states it as open. It proves nothing about it.
- G3, Electroweak symmetry breaking in Physlib: Queued. Physlib states the gauge group inclusion and the Higgs potential. It proves no breaking theorem. This run proves the abstract breaking only.
- G4, Gauge boson masses in real QFT: Queued. This run proves W and Z mass relations in an abstract model. It does not prove them in quantum field theory.
- G5, Yukawa masses in real QFT: Queued. This run proves Yukawa mass equals coupling times vacuum value in an abstract model. It does not prove fermion masses in quantum field theory.
- G6, CKM unitarity as a full theorem: Queued. This run proves row norms and row orthogonality in an abstract matrix. It does not prove the full CKM unitarity theorem.
- G7, Renormalization: Queued. No renormalization result exists in this run.
- G8, Full Standard Model Lagrangian dynamics: Queued. No Lagrangian, no scattering, and no loop result exists in this run.
- G9, Kerr stability: Queued. This run proves nothing about Kerr stability.
- G10, Navier-Stokes proof claim: Queued. The claim stays contested, not proved. Run 5 owns it.
- G11, Mathlib version: Queued. The plan baseline is Lean 4.23.0 and Mathlib v4.23.0. lean-geometry-pde uses Mathlib v4.36.0 and toolchain v4.36.0. The version is not locked.
- G12, Units: Queued. The lean-units run owns physical units.

## Accepted gaps

- Accepted: none.

## Counts

- Fixed: 2.
- Queued: 12.
- Accepted: 0.
