# lean-standard-model

[![Lean](https://github.com/richardsondx/lean-standard-model/actions/workflows/lean.yml/badge.svg)](https://github.com/richardsondx/lean-standard-model/actions/workflows/lean.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.23.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.23.0)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)


The Standard Model in standalone Lean core, with no Mathlib import. It builds the gauge factors, anomaly cancellation, the Higgs potential and vacuum value, W and Z masses, a massless photon, Yukawa masses, and the CKM matrix in an abstract model. Lean checks every theorem.

## Part of Physics in Lean

This project is part of [Physics in Lean](https://github.com/richardsondx/physics-in-lean). Physics in Lean builds the Lean libraries that physics needs. Lean checks every definition in the program.

## Where it sits

| **UPSTREAM** · [Mathlib](https://github.com/leanprover-community/mathlib4) ↑ |
| --- |
| Mathlib gives the base: manifolds, analysis, and algebra. This project builds on that base. |
| **THIS PROJECT** |
| A Tier 1 pilot. It uses standalone Lean core, with no Mathlib import. It builds on no floor repo. |
| **ADJACENT** · [Physlib](https://github.com/leanprover-community/physlib) → · [CSLib](https://github.com/leanprover/cslib) → |
| Physlib is the community physics library in Lean. CSLib is the community computer science library in Lean. This project is separate from both. |

## Status

Pilot done. Tier 1, 29 Nov 2026, judge verdict v01.

## What Lean has checked

66 theorems. 63 depend on no axioms. 3 depend on propext only, and those 3 are the CKM theorems.

The 29 Standard Model theorems:

- `gauge_factors_distinct` in [lean/StandardModel.lean](lean/StandardModel.lean): the three gauge factors are distinct. Axioms: none.
- `gauge_factor_cases` in [lean/StandardModel.lean](lean/StandardModel.lean): every gauge factor is one of the three. Axioms: none.
- `anomaly_su3_cancels` in [lean/StandardModel.lean](lean/StandardModel.lean): the SU(3) anomaly cancels for a family. Axioms: none.
- `anomaly_su2_cancels` in [lean/StandardModel.lean](lean/StandardModel.lean): the SU(2) anomaly cancels for a family. Axioms: none.
- `anomaly_grav_cancels` in [lean/StandardModel.lean](lean/StandardModel.lean): the gravitational anomaly cancels for a family. Axioms: none.
- `anomaly_total_cancels` in [lean/StandardModel.lean](lean/StandardModel.lean): the total anomaly cancels for a family. Axioms: none.
- `higgs_potential_at_zero` in [lean/StandardModel.lean](lean/StandardModel.lean): the Higgs potential at zero is zero. Axioms: none.
- `vev_sq_pos` in [lean/StandardModel.lean](lean/StandardModel.lean): the vacuum value squared is positive. Axioms: none.
- `vev_ne_zero` in [lean/StandardModel.lean](lean/StandardModel.lean): the vacuum value is nonzero. Axioms: none.
- `higgs_mass_sq_pos` in [lean/StandardModel.lean](lean/StandardModel.lean): the Higgs mass squared is positive. Axioms: none.
- `vev_sq_eq` in [lean/StandardModel.lean](lean/StandardModel.lean): the vacuum value squared equals the value set by the potential. Axioms: none.
- `lam_mul_vevSq` in [lean/StandardModel.lean](lean/StandardModel.lean): the quartic coupling times the vacuum value squared. Axioms: none.
- `higgs_potential_factor` in [lean/StandardModel.lean](lean/StandardModel.lean): the Higgs potential factors at the vacuum value. Axioms: none.
- `higgs_potential_at_vev_neg` in [lean/StandardModel.lean](lean/StandardModel.lean): the Higgs potential at the vacuum value is negative. Axioms: none.
- `higgs_breaks_symmetry` in [lean/StandardModel.lean](lean/StandardModel.lean): the Higgs vacuum breaks the symmetry. Axioms: none.
- `w_mass_pos` in [lean/StandardModel.lean](lean/StandardModel.lean): the W mass is positive. Axioms: none.
- `w_mass_ne_zero` in [lean/StandardModel.lean](lean/StandardModel.lean): the W mass is nonzero. Axioms: none.
- `z_mass_pos` in [lean/StandardModel.lean](lean/StandardModel.lean): the Z mass is positive. Axioms: none.
- `z_mass_gt_w` in [lean/StandardModel.lean](lean/StandardModel.lean): the Z mass is greater than the W mass. Axioms: none.
- `photon_massless` in [lean/StandardModel.lean](lean/StandardModel.lean): the photon mass is zero. Axioms: none.
- `weak_mixing_trig` in [lean/StandardModel.lean](lean/StandardModel.lean): the weak mixing angle satisfies the trig relation. Axioms: none.
- `electric_coupling_pos` in [lean/StandardModel.lean](lean/StandardModel.lean): the electric coupling is positive. Axioms: none.
- `electric_coupling_eq` in [lean/StandardModel.lean](lean/StandardModel.lean): the electric coupling equals the value set by the gauge couplings. Axioms: none.
- `w_mass_relation` in [lean/StandardModel.lean](lean/StandardModel.lean): the W mass follows its relation to the Z mass and the mixing angle. Axioms: none.
- `yukawa_mass_pos` in [lean/StandardModel.lean](lean/StandardModel.lean): the Yukawa mass is positive. Axioms: none.
- `yukawa_mass_eq` in [lean/StandardModel.lean](lean/StandardModel.lean): the Yukawa mass equals coupling times vacuum value. Axioms: none.
- `ckm_row_norm` in [lean/StandardModel.lean](lean/StandardModel.lean): each CKM row has norm one. Axioms: propext.
- `ckm_rows_orthogonal` in [lean/StandardModel.lean](lean/StandardModel.lean): the CKM rows are orthogonal. Axioms: propext.
- `ckm_entry_sq_le_one` in [lean/StandardModel.lean](lean/StandardModel.lean): each CKM entry squared is at most one. Axioms: propext.

The other 37 theorems are scalar helpers about the abstract ordered field: negation, order, logs, and products. All 37 depend on no axioms.

Lean exits 0, no sorry, no admit. No theorem uses Classical.choice, Quot.sound, or sorryAx.

## What this project covers

- The gauge factors SU(3), SU(2), and U(1).
- Anomaly cancellation for a family.
- The Higgs potential, vacuum value, and Higgs mass.
- W and Z masses, a massless photon, and weak mixing.
- Yukawa masses.
- The CKM matrix: row norms, row orthogonality, and entry bounds.
- A scalar field with order, logs, and inverses.

## What this project does not claim

- It does not prove the Yang-Mills mass gap. That problem stays open.
- It does not prove electroweak symmetry breaking in real QFT. It proves the abstract breaking only.
- It does not prove W and Z masses in real QFT. It proves them in an abstract model only.
- It does not prove Yukawa masses in real QFT. It proves them in an abstract model only.
- It does not prove full CKM unitarity. It proves row norms and row orthogonality in an abstract matrix only.
- It proves no renormalization result.
- It proves no Lagrangian dynamics, no scattering, and no loop result.
- It does not claim any open problem as proved.

Those items stay open. See [GAP-v01.md](GAP-v01.md).

## Next work

- Mathlib integration.
- Electroweak symmetry breaking in real QFT.
- Gauge boson masses in real QFT.
- Yukawa masses in real QFT.
- CKM unitarity as a full theorem.
- Renormalization.
- Full Standard Model Lagrangian dynamics.

Each item needs its own approval and its own run.

## How to build and check it

Baseline: Lean 4.23.0, standalone Lean core, no Mathlib import.

```bash
cd lean
lean StandardModel.lean
```

Exit 0, no sorry. The check log is in the run report. The run report is [final-report.md](final-report.md). The audit is in [audit-v01.md](audit-v01.md). The judge verdict is [judge-verdict.md](judge-verdict.md).

Every file must pass with exit 0. Every file must have no sorry. Every file may use only three axioms: propext, Classical.choice, and Quot.sound.

## The rules

- Every item needs Lean exit 0, no sorry, and only three axioms: propext, Classical.choice, Quot.sound.
- A definition with no theorem is a definition. We label a theorem about algebra as algebra.
- We claim no proof unless Lean checks it. Each gap file lists every hypothesis with no Lean proof. For each one, it names the paper and theorem that prove it in mathematics. If no paper proves it, the file says `open`.
- AI tools draft the Lean code. Lean checks every claim. An independent judge pass checks each claim against the files. A human approves each push.

## How it relates to the other projects

This project is a Tier 1 pilot. It builds on no floor repo. It uses standalone Lean core, with no Mathlib import. The hub index is [physics-in-lean](https://github.com/richardsondx/physics-in-lean).

## Prior work

Physlib has the gauge group, the CKM matrix, the Higgs potential, and anomaly cancellation. It states the gauge group inclusion and the Higgs potential. It proves no electroweak breaking theorem. Mathlib has no Standard Model paths: the six checked paths return 404. This repo builds the abstract Standard Model layer under those pieces. Full detail is in [audit-v01.md](audit-v01.md).

## References

Full detail sits in [GAP-v01.md](GAP-v01.md) and [audit-v01.md](audit-v01.md).

## Citing the project

To cite this library, use:

```bibtex
@misc{lean-standard-model,
  author = {Dackam, Richardson and the Physics in Lean community},
  title = {lean-standard-model: The Standard Model in Lean},
  year = {2026},
  publisher = {GitHub},
  journal = {GitHub repository},
  howpublished = {\url{https://github.com/richardsondx/lean-standard-model}},
}
```

Cite the hub for the program as a whole. Cite this repo for this library only.

## Author

Richardson Dackam, independent researcher, Toronto, Canada.
LinkedIn: https://linkedin.com/in/richardsondx
X: https://x.com/RichardsonDx

## License

MIT. See LICENSE.
