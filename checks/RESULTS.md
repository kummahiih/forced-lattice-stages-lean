# Local replay on 31 December 2026

**Passed.** Lean built the library. The dependency audit and Lean's kernel replay each covered all 37 project modules, including the root. The audit counted 618 theorem declarations, including generated and private declarations. Several declarations can support a single result in the paper.

The run used a separate project build directory with prebuilt dependencies, Lean 4.35.0 on Linux x86-64 and Mathlib at [56a0058](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). Lake printed advisory messages about importing Mathlib's new-style modules from traditional Lean files. No proof failed. The checked source files were compared byte for byte with the repository sources.

Run [replay.sh](../replay.sh) from the root to reproduce the checks. The output below summarizes a local run. A separate certXiv replay is required for a certXiv status. The [claim map](../CLAIMS.md) describes the mathematical scope.

## Build and audit summary

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
Build completed successfully (2380 jobs).
PASS 618 theorem declarations. Axioms used [Quot.sound, Classical.choice, propext]
PASS Every source module was imported, audited and replayed.
```

## Actual conclusions and dependencies

The following output comes from Lean's `#check` and `#print axioms` after importing the root library. The first statement has no external premises. The second takes only the prime and size conditions shown.

```text
ForcedLatticeStages.Example.noncyclic_counterexample :
  Fintype.card (Averaging.Blocks 14) + Fintype.card (Averaging.Blocks 14) = 252 ∧
    (∀ (M : AddSubgroup ((Averaging.Blocks 14 → ℤ) × (Averaging.Blocks 14 → ℤ))),
        Fits (Example.target 83 14) M →
          Nat.card ↥(FromLattice.common M) = 83 ^ 2 ∧ ¬IsAddCyclic ↥(FromLattice.common M)) ∧
      (∀ (M : AddSubgroup ((Averaging.Blocks 14 → ℤ) × (Averaging.Blocks 14 → ℤ))),
          Fits (Example.target 83 14) M → Metric.last 83 (sectionAt M) < Metric.first (projected M)) ∧
        ∃ M N,
          Fits (Example.target 83 14) M ∧
            Fits (Example.target 83 14) N ∧ Metric.first (projected N) ≤ Metric.last 83 (sectionAt M)
ForcedLatticeStages.Example.slope_thresholds {q p : ℕ} [Fact (Nat.Prime p)] (hq : 0 < q) (hp : 5 ≤ p) :
  ((∀ (M : AddSubgroup ((Averaging.Blocks q → ℤ) × (Averaging.Blocks q → ℤ))),
        Fits (Example.target p q) M → Metric.last p (sectionAt M) < Metric.first (projected M)) ↔
      p ^ 4 < 1260 * q ^ 4) ∧
    ((∀ (M N : AddSubgroup ((Averaging.Blocks q → ℤ) × (Averaging.Blocks q → ℤ))),
        Fits (Example.target p q) M →
          Fits (Example.target p q) N → Metric.last p (sectionAt M) < Metric.first (projected N)) ↔
      p ^ 4 < 1225 * q ^ 4)
'ForcedLatticeStages.Example.noncyclic_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'ForcedLatticeStages.Example.slope_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ForcedLatticeStages.Example.numerical_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
'ForcedLatticeStages.Example.numerical_gap_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
'ForcedLatticeStages.compatible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ForcedLatticeStages.minimum_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'ForcedLatticeStages.squarefree_independence' depends on axioms: [propext, Classical.choice, Quot.sound]
'ForcedLatticeStages.Plane.matches_iff_projectivity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ForcedLatticeStages.Metric.product_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ForcedLatticeStages.Compression.Optimal.sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'ForcedLatticeStages.MinorBounds.reduce_to_retained_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'ForcedLatticeStages.Exchange.rank_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Replay coverage

| Module | Theorem declarations | Kernel replay |
| --- | ---: | --- |
| [ForcedLatticeStages](../ForcedLatticeStages.lean) | 0 | Passed |
| [AllRanks](../ForcedLatticeStages/AllRanks.lean) | 23 | Passed |
| [Averaging](../ForcedLatticeStages/Averaging.lean) | 43 | Passed |
| [CauchyBinet](../ForcedLatticeStages/CauchyBinet.lean) | 12 | Passed |
| [CodeLink](../ForcedLatticeStages/CodeLink.lean) | 13 | Passed |
| [Compression](../ForcedLatticeStages/Compression.lean) | 5 | Passed |
| [Coordinates](../ForcedLatticeStages/Coordinates.lean) | 14 | Passed |
| [Copies](../ForcedLatticeStages/Copies.lean) | 19 | Passed |
| [Counterexample](../ForcedLatticeStages/Counterexample.lean) | 9 | Passed |
| [Cyclic](../ForcedLatticeStages/Cyclic.lean) | 15 | Passed |
| [Dual](../ForcedLatticeStages/Dual.lean) | 12 | Passed |
| [Exchange](../ForcedLatticeStages/Exchange.lean) | 40 | Passed |
| [Extrema](../ForcedLatticeStages/Extrema.lean) | 11 | Passed |
| [Fiber](../ForcedLatticeStages/Fiber.lean) | 10 | Passed |
| [FirstSlope](../ForcedLatticeStages/FirstSlope.lean) | 10 | Passed |
| [Forcing](../ForcedLatticeStages/Forcing.lean) | 7 | Passed |
| [FourLines](../ForcedLatticeStages/FourLines.lean) | 36 | Passed |
| [FourLinesConverse](../ForcedLatticeStages/FourLinesConverse.lean) | 17 | Passed |
| [FullRank](../ForcedLatticeStages/FullRank.lean) | 12 | Passed |
| [Gluing](../ForcedLatticeStages/Gluing.lean) | 14 | Passed |
| [Harmonic](../ForcedLatticeStages/Harmonic.lean) | 49 | Passed |
| [LogTests](../ForcedLatticeStages/LogTests.lean) | 10 | Passed |
| [MinorBounds](../ForcedLatticeStages/MinorBounds.lean) | 67 | Passed |
| [NumericalGaps](../ForcedLatticeStages/NumericalGaps.lean) | 17 | Passed |
| [Observations](../ForcedLatticeStages/Observations.lean) | 32 | Passed |
| [Optimal](../ForcedLatticeStages/Optimal.lean) | 6 | Passed |
| [Plane](../ForcedLatticeStages/Plane.lean) | 18 | Passed |
| [Prices](../ForcedLatticeStages/Prices.lean) | 16 | Passed |
| [Products](../ForcedLatticeStages/Products.lean) | 3 | Passed |
| [Profile](../ForcedLatticeStages/Profile.lean) | 13 | Passed |
| [Readings](../ForcedLatticeStages/Readings.lean) | 10 | Passed |
| [Reflections](../ForcedLatticeStages/Reflections.lean) | 8 | Passed |
| [Rescale](../ForcedLatticeStages/Rescale.lean) | 18 | Passed |
| [Rigidity](../ForcedLatticeStages/Rigidity.lean) | 10 | Passed |
| [ScaledSlope](../ForcedLatticeStages/ScaledSlope.lean) | 6 | Passed |
| [Thresholds](../ForcedLatticeStages/Thresholds.lean) | 9 | Passed |
| [Witnesses](../ForcedLatticeStages/Witnesses.lean) | 4 | Passed |
