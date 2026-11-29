# Audit v01, Physics in Lean 8, lean-standard-model

- Version: audit-v01
- Date: 2026-11-29
- Run: handover-physics-in-lean-08-standard-model-2026-11-28
- Predicate: pred-sm-v01
- Repo owner: leanprover-community
- Physlib commit: 044fec03c76fa14d51aa542517618eeb2151d4e4
- Mathlib commit: 02a839bc624a28155c9f37ede1e7945c955633f4
- Lean: 4.23.0, `$HOME/.elan/bin/lean`
- Raw fetches saved in: audit-raw/

## Fetch bases

- Physlib base: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4
- Mathlib base: https://raw.githubusercontent.com/leanprover-community/mathlib4/02a839bc624a28155c9f37ede1e7945c955633f4

All files below were fetched with plain `curl -sSL` from those bases on
2026-11-29. The Physlib tree at that commit was checked through the
GitHub API and holds 1816 blobs (2344 tree entries), matching the
Stage 1 count of 1816 blobs.

## Physlib files fetched (all HTTP 200)

Counts use `grep -cE '^[[:space:]]*(theorem|lemma|def|abbrev|structure|instance|axiom)[[:space:]]'`
per file. `def` counts include `noncomputable def`.

### GaugeGroup/Basic.lean

- Remote path: Physlib/Particles/StandardModel/GaugeGroup/Basic.lean
- Full URL: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/Particles/StandardModel/GaugeGroup/Basic.lean
- Local file: audit-raw/GaugeGroup-Basic.lean
- Lines: 742
- SHA256: 570e779e4529b025f361b075f709c7c8e15320767914db2c76a4bec4323886f1
- Counts: theorem 0, lemma 62, def 28, abbrev 1, structure 0, instance 6, axiom 0, sorry 0
- Identifiers: line 39 `abbrev GaugeGroupI : Type`, line 45 `def toSU3`,
  line 51 `def toSU2`, line 63 `lemma ext`, line 87
  `noncomputable def diagSU2`, line 161
  `noncomputable def gaugeGroupℤ₆UnitaryOfRoot`, line 175
  `noncomputable def gaugeGroupℤ₆SU3OfRoot`.
- What it is: the gauge group SU(3) x SU(2) x U(1) as a product of
  unitary groups, with projections and the Z6 subgroup. No theorem
  about electroweak symmetry breaking or gauge boson masses.

### GaugeGroup/Unbroken.lean

- Remote path: Physlib/Particles/StandardModel/GaugeGroup/Unbroken.lean
- Full URL: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/Particles/StandardModel/GaugeGroup/Unbroken.lean
- Local file: audit-raw/GaugeGroup-Unbroken.lean
- Lines: 72
- SHA256: a4d84819927a56ac0f2894ae9ee956b3eca98c957194327a2651976de749b03b
- Counts: theorem 0, lemma 3, def 1, abbrev 1, structure 0, instance 0, axiom 0, sorry 0
- Identifiers: line 49 `abbrev UnbrokenGaugeGroupI : Type`,
  line 54 `noncomputable def incl`, line 61 `lemma incl_toSU3`,
  line 64 `lemma incl_toSU2`, line 68 `lemma incl_toU1`.
- What it is: the unbroken SU(3) x U(1) subgroup and its inclusion.
  The inclusion is stated, not a breaking theorem.

### Fermions/QuarkDoublet.lean

- Remote path: Physlib/Particles/StandardModel/Fermions/QuarkDoublet.lean
- Full URL: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/Particles/StandardModel/Fermions/QuarkDoublet.lean
- Local file: audit-raw/Fermions-QuarkDoublet.lean
- Lines: 235
- SHA256: e7d537fcafba1b709962b38009d1d5423d23ac581fb7bc29e75aa724e4fc527a
- Counts: theorem 0, lemma 10, def 5, abbrev 0, structure 1, instance 2, axiom 0, sorry 0
- Identifiers: line 30 `structure QuarkDoublet`, line 43 `def valEquiv`,
  line 60 `def valLinEquiv`, line 127 `lemma repGaugeGroupI_tmul`,
  line 206 `lemma gaugeGroup_subgroup_ℤ₆_le_ker_repGaugeGroupI`.
- What it is: the left-handed quark doublet and its gauge representation.

### Fermions/LeptonDoublet.lean

- Remote path: Physlib/Particles/StandardModel/Fermions/LeptonDoublet.lean
- Full URL: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/Particles/StandardModel/Fermions/LeptonDoublet.lean
- Local file: audit-raw/Fermions-LeptonDoublet.lean
- Lines: 298
- SHA256: 7c5998bb04c91db1108e2535e78195e48dbc9e206562741d8258a9b6bbefab58
- Counts: theorem 0, lemma 10, def 5, abbrev 0, structure 1, instance 2, axiom 0, sorry 0
- Identifiers: same shape as the quark doublet (structure, valEquiv,
  valLinEquiv, representation lemmas).

### Fermions/UpSinglet.lean

- Remote path: Physlib/Particles/StandardModel/Fermions/UpSinglet.lean
- Full URL: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/Particles/StandardModel/Fermions/UpSinglet.lean
- Local file: audit-raw/Fermions-UpSinglet.lean
- Lines: 212
- SHA256: 49da729927d6ae42a3550fbf68be1fcb752ea873e94bff8623bad0f8ef671cb0
- Counts: theorem 0, lemma 10, def 5, abbrev 0, structure 1, instance 2, axiom 0, sorry 0

### Fermions/DownSinglet.lean

- Remote path: Physlib/Particles/StandardModel/Fermions/DownSinglet.lean
- Full URL: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/Particles/StandardModel/Fermions/DownSinglet.lean
- Local file: audit-raw/Fermions-DownSinglet.lean
- Lines: 292
- SHA256: a07aea92d7b6df580be7103c9897a165bc63d59596a43b359b9e973ab3d04e8d
- Counts: theorem 0, lemma 10, def 5, abbrev 0, structure 1, instance 2, axiom 0, sorry 0

### Fermions/LeptonSinglet.lean

- Remote path: Physlib/Particles/StandardModel/Fermions/LeptonSinglet.lean
- Full URL: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/Particles/StandardModel/Fermions/LeptonSinglet.lean
- Local file: audit-raw/Fermions-LeptonSinglet.lean
- Lines: 226
- SHA256: 46939ca0e4e56020a90e8cf8b398eb7707939d91d718efebf98f37763ffb0399
- Counts: theorem 0, lemma 10, def 5, abbrev 0, structure 1, instance 2, axiom 0, sorry 0

### HiggsBoson/Basic.lean

- Remote path: Physlib/Particles/StandardModel/HiggsBoson/Basic.lean
- Full URL: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/Particles/StandardModel/HiggsBoson/Basic.lean
- Local file: audit-raw/HiggsBoson-Basic.lean
- Lines: 962
- SHA256: 1031bd6b9250fc3902526bddfeb349f1003e2d018248a08ece58d061f70fb9a2
- Counts: theorem 1, lemma 51, def 8, abbrev 3, structure 0, instance 2, axiom 0, sorry 0
- Identifiers: line 109 `abbrev HiggsVec`, line 122 `def orthonormBasis`,
  line 139 `def ofReal`, line 164 `def repGaugeGroupI`,
  line 180 `lemma repGaugeGroupI_apply`,
  line 211 `lemma repGaugeGroupI_norm`.
- What it is: the Higgs field as a 2-vector and its gauge representation.
  No mass-generation theorem.

### HiggsBoson/Potential.lean

- Remote path: Physlib/Particles/StandardModel/HiggsBoson/Potential.lean
- Full URL: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/Particles/StandardModel/HiggsBoson/Potential.lean
- Local file: audit-raw/HiggsBoson-Potential.lean
- Lines: 494
- SHA256: a9af61e76352dd9355272a03737cce85bfd57a291f390b70f379a40361e46bfe
- Counts: theorem 1, lemma 31, def 4, abbrev 0, structure 1, instance 0, axiom 0, sorry 0
- Identifiers: line 63 `structure Potential`, line 77 `def toFun`,
  line 88 `lemma toFun_smooth`, line 95 `def neg`,
  line 126 `lemma complete_square`, line 133 `lemma as_quad`,
  line 140 `lemma toFun_eq_zero_iff`.
- What it is: the Higgs potential, its smoothness, boundedness
  criterion, and completing the square. The minimizing field values
  are described only at zero quartic coupling. No theorem that the
  minimum sits at a nonzero vacuum value with a positive Higgs mass.

### HiggsBoson/EffectivePotential.lean

- Remote path: Physlib/Particles/StandardModel/HiggsBoson/EffectivePotential.lean
- Full URL: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/Particles/StandardModel/HiggsBoson/EffectivePotential.lean
- Local file: audit-raw/HiggsBoson-EffectivePotential.lean
- Lines: 235
- SHA256: 379c5e17b0bd39645a937d62a773908952745345a92d2822efab40fe020181bf
- Counts: theorem 0, lemma 15, def 4, abbrev 1, structure 0, instance 0, axiom 0, sorry 0
- Identifiers: line 46 `def IsInvariant`, line 52 `lemma eq_on_orbits`,
  line 87 `def polynomial`.

### AnomalyCancellation/Basic.lean

- Remote path: Physlib/Particles/StandardModel/AnomalyCancellation/Basic.lean
- Full URL: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/Particles/StandardModel/AnomalyCancellation/Basic.lean
- Local file: audit-raw/AnomalyCancellation-Basic.lean
- Lines: 324
- SHA256: 32385bb5a04c9049e9b2115b348dfbfe2bc945c2888952635876f2acac49e679
- Counts: theorem 0, lemma 10, def 12, abbrev 5, structure 0, instance 0, axiom 0, sorry 0
- Identifiers: line 24 `def SMCharges`, line 28 `def SMSpecies`,
  line 35 `lemma sum_SMSpecies_numberCharges_one`,
  line 45 `def toSpeciesEquiv`, line 51 `def toSpecies`,
  line 72 `abbrev Q`, line 75 `abbrev U`, line 78 `abbrev D`,
  line 81 `abbrev L`, line 115 `lemma accGrav_ext`,
  line 145 `lemma accSU2_ext`.
- What it is: anomaly charges as rational vectors, with extensionality
  lemmas for the gravitational and SU(2) anomaly maps. The
  cancellation itself is data about the charges, not a theorem that
  the Standard Model family cancels.

### Representations.lean

- Remote path: Physlib/Particles/StandardModel/Representations.lean
- Full URL: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/Particles/StandardModel/Representations.lean
- Local file: audit-raw/Representations.lean
- Lines: 65
- SHA256: e5360897d3c1dff6551a9d7608905a9eafd939c8c32c2c98c8baf86eacf83b82
- Counts: theorem 0, lemma 1, def 3, abbrev 0, structure 0, instance 0, axiom 0, sorry 0
- Identifiers: line 49 `def fundamentalSU2`,
  line 54 `lemma repU1_fundamentalSU2_commute`.

### CKMMatrix/Basic.lean (corrected path)

- Assumed path (Stage 1): Physlib/Particles/StandardModel/FlavorPhysics/CKMMatrix/Basic.lean
- That path returns HTTP 404. The same 404 came back for
  FlavorPhysics/CKMMatrix.lean, CKMMatrix/Basic.lean under
  StandardModel, FlavorPhysics/CKM/Basic.lean, and
  FlavorPhysics/Basic.lean under StandardModel.
- Real path, found from the GitHub tree API at the same commit:
  Physlib/Particles/FlavorPhysics/CKMMatrix/Basic.lean
- Full URL: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/Particles/FlavorPhysics/CKMMatrix/Basic.lean
- Local file: audit-raw/CKMMatrix-Basic.lean
- Lines: 358
- SHA256: 2755101f2f5ece3a7e863cb65e517d0425940213cd97ab91f67ac44faf8b367c
- Counts: theorem 0, lemma 22, def 13, abbrev 9, structure 0, instance 1, axiom 0, sorry 0
- Identifiers: line 32 `def phaseShiftMatrix`, line 62 `def phaseShift`,
  line 76 `def PhaseShiftRelation`, line 110 `def CKMMatrix : Type :=
  unitaryGroup (Fin 3) ℂ`.
- What it is: the CKM matrix as a unitary group, with phase-shift
  relations. Unitarity is the definition (unitary group), not a
  theorem proved from row norms.

### CKMMatrix/Rows.lean

- Remote path: Physlib/Particles/FlavorPhysics/CKMMatrix/Rows.lean
- Full URL: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/Particles/FlavorPhysics/CKMMatrix/Rows.lean
- Local file: audit-raw/CKMMatrix-Rows.lean
- Lines: 354
- SHA256: 7fb2a93ae6f30929abdca3dca7b99f6de2f2424ce068f4dfc9d7d276d252c629
- Counts: theorem 0, lemma 23, def 6, abbrev 0, structure 0, instance 0, axiom 0, sorry 0

### CKMMatrix/Relations.lean

- Remote path: Physlib/Particles/FlavorPhysics/CKMMatrix/Relations.lean
- Full URL: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/Particles/FlavorPhysics/CKMMatrix/Relations.lean
- Local file: audit-raw/CKMMatrix-Relations.lean
- Lines: 392
- SHA256: 976ea271822f9eb1c20483b8bd319871b0bd652e9c57e967c40019e6ec411f6a
- Counts: theorem 0, lemma 37, def 0, abbrev 0, structure 0, instance 0, axiom 0, sorry 0

### WicksTheorem.lean

- Remote path: Physlib/QFT/PerturbationTheory/WickAlgebra/WicksTheorem.lean
- Full URL: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/QFT/PerturbationTheory/WickAlgebra/WicksTheorem.lean
- Local file: audit-raw/WicksTheorem.lean
- Lines: 102
- SHA256: 0a9c29aaaf9973b857b46c002164958f1d57f5d47c9835b82a9db47c08041b57
- Counts: theorem 1, lemma 1, def 0, abbrev 0, structure 0, instance 0, axiom 0, sorry 0
- Identifiers: line 42 `lemma wicks_theorem_congr`,
  line 79 `theorem wicks_theorem`.

### GlimmJaffe/Axioms.lean

- Remote path: Physlib/QFT/Euclidean/GlimmJaffe/Axioms.lean
- Full URL: https://raw.githubusercontent.com/leanprover-community/physlib/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/QFT/Euclidean/GlimmJaffe/Axioms.lean
- Local file: audit-raw/GlimmJaffe-Axioms.lean
- Lines: 145
- SHA256: b653f92f3ea92b8fef25118040818800180d9f06af4a4ea68e517ca6d07c2fcd
- Counts: theorem 0, lemma 0, def 6, abbrev 0, structure 1, instance 0, axiom 0, sorry 0
- Identifiers: line 75 `def OS0Analyticity`, line 81 `def TwoPointIntegrable`,
  line 89 `def OS1Regularity`, line 99 `def OS2EuclideanInvariance`,
  line 107 `def OS3ReflectionPositivity`, line 118 `def OS4Ergodicity`,
  line 131 `structure GlimmJaffeAxioms`.

## Mathlib paths tried (all HTTP 404)

Base: https://raw.githubusercontent.com/leanprover-community/mathlib4/02a839bc624a28155c9f37ede1e7945c955633f4

- Mathlib/Physics/StandardModel.lean: 404
- Mathlib/Physics/StandardModel/Basic.lean: 404
- Mathlib/Physics/GaugeTheory.lean: 404
- Mathlib/Physics/QuantumFieldTheory.lean: 404
- Mathlib/Physics/StandardModel/GaugeGroup.lean: 404
- Mathlib/Physics.lean: 404

Mathlib has no Standard Model library at this commit, by these paths.

## The gap, verified from the fetches

- `grep -rn "ElectroweakBreaking" audit-raw/*.lean` prints no matches:
  no such identifier exists in any fetched Physlib file.
- `grep -rni "symmetry breaking" audit-raw/*.lean` prints no matches
  for a symmetry-breaking theorem, and no fetched file states a gauge
  boson mass, a Yukawa mass, or CKM unitarity as a theorem proved
  from row norms.
- Physlib states: the gauge group (`GaugeGroupI`, line 39 of
  GaugeGroup/Basic.lean), fermion representations (for example
  `QuarkDoublet`, line 30), the Higgs potential (`Potential`, line 63
  of HiggsBoson/Potential.lean), anomaly charges (`SMCharges`, line 24
  of AnomalyCancellation/Basic.lean), and the CKM matrix as a unitary
  group (`CKMMatrix`, line 110 of CKMMatrix/Basic.lean).
- Physlib does not prove: electroweak symmetry breaking, gauge boson
  mass generation, a Yukawa mass theorem, or CKM unitarity from row
  norms. That is the bottleneck this run's Lean floor addresses in
  the abstract model.

## Open problems, not proved

- The Yang-Mills mass gap is an open Millennium problem. This run
  states it as open and queued, never proved.
- Kerr stability and Navier-Stokes are not proved here either.
- The Lean file in this run proves theorems in an abstract model
  only. It does not add anything to Physlib or Mathlib.
