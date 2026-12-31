import ForcedLatticeStages.LogTests
import ForcedLatticeStages.Dual

/-!
# Theorem 7, in actual Euclidean row slopes

The quantifiers range over all finite-index subgroups fitting the table.
Neither a presentation nor an estimate on any rank is an assumption.
-/

namespace ForcedLatticeStages.Example
open Averaging Harmonic FourLines ForcedLatticeStages.Metric

variable {q p : ℕ} [Fact p.Prime]

theorem two_ne (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  have := (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt
    (by decide : 0 < 2) (by omega))
  simpa using this

theorem spectra (hq : 0 < q) (hp : 5 ≤ p) {M} (hm : Fits (target p q) M) :
    (spectrum (annihilates p (sectionAt M))).Nonempty ∧
    (spectrum (· ∈ projected M)).Nonempty := by
  let z : Blocks q → ℤ := fun _ => p
  have hz : z ≠ 0 := by
    intro he
    have H := congrFun he (.inl ⟨0,hq⟩)
    change (p : ℤ) = 0 at H
    omega
  have hz' : reduce (Blocks q) p z = 0 := by
    funext i
    change ((p : ℤ) : ZMod p) = 0
    simp
  constructor
  · apply spectrum_of_vector hz
    intro a _
    rw [hz', zero_dotProduct]
  · obtain ⟨u,v,x,hu,_,hx,rfl⟩ := classified hq (two_ne hp) hm
    apply spectrum_of_vector hz
    apply (projected_iff hq hx hu v z).mpr
    rw [hz']
    exact Submodule.zero_mem _

/-- Comparison on the whole observation fiber and on the Cartesian product
of that fiber with itself, using base-two log-covolume slopes. -/
theorem slope_thresholds (hq : 0 < q) (hp : 5 ≤ p) :
    ((∀ M, Fits (target p q) M → last p (sectionAt M) < Metric.first (projected M)) ↔
      p^4 < 1260*q^4) ∧
    ((∀ M N, Fits (target p q) M → Fits (target p q) N →
      last p (sectionAt M) < Metric.first (projected N)) ↔ p^4 < 1225*q^4) := by
  let f := Fintype.equivFin (Blocks q)
  let _ := LinearOrder.lift' f f.injective
  obtain ⟨joint, separate⟩ := fiber_thresholds hq hp
  have h {M N} (hm : Fits (target p q) M) (hn : Fits (target p q) N) :=
    test_iff (show 0 < p by omega) (spectra hq hp hm).1 (spectra hq hp hn).2
  rw [← joint, ← separate]
  exact ⟨forall_congr' fun M => forall_congr' fun hm => (h hm hm).symm,
    forall_congr' fun M => forall_congr' fun N =>
      forall_congr' fun hm => forall_congr' fun hn => (h hm hn).symm⟩

local instance : Fact (Nat.Prime 83) := ⟨by decide⟩

/-- An unconditional counterexample to independent optimization in the
strict dual-slope test. Two fitting lattices can reverse the inequality
when the section of one is paired with the projection of the other. -/
theorem noncyclic_counterexample :
    Fintype.card (Blocks 14) + Fintype.card (Blocks 14) = 252 ∧
    (∀ M, Fits (target 83 14) M →
      Nat.card (FromLattice.common M) = 83^2 ∧ ¬ IsAddCyclic (FromLattice.common M)) ∧
    (∀ M, Fits (target 83 14) M → last 83 (sectionAt M) < Metric.first (projected M)) ∧
    ∃ M N, Fits (target 83 14) M ∧ Fits (target 83 14) N ∧
      Metric.first (projected N) ≤ last 83 (sectionAt M) := by
  obtain ⟨joint, sep⟩ := slope_thresholds (q := 14) (p := 83) (by decide) (by decide)
  refine ⟨profile_83.1,profile_83.2.2.2,joint.mpr (by decide),?_⟩
  have bad := sep.not.mpr (by decide)
  push Not at bad
  exact bad

end ForcedLatticeStages.Example
