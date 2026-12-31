import ForcedLatticeStages.CodeLink
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Scaling the Euclidean dual

For any additive subgroup K between pℤ^E and ℤ^E, the scaled dual pK*
is exactly the integer inverse image of the mod-p annihilator. The proof
works over any field of characteristic zero, with the ordinary dot product.
-/

namespace ForcedLatticeStages.Dual

variable {E : Type} [Fintype E] {p : ℕ} {K : AddSubgroup (E → ℤ)}
  {R : Type} [Field R]

/-- View an integral vector as a vector over the ambient field. -/
def embed (R : Type) [Field R] (z : E → ℤ) : E → R := fun i => z i

/-- All vectors having integral scalar product with every element of K. -/
def dual (R : Type) [Field R] (K : AddSubgroup (E → ℤ)) : Set (E → R) :=
  {y | ∀ a ∈ K, ∃ k : ℤ, y ⬝ᵥ embed R a = (k : R)}

/-- Inverse image in the integer grid of the modular annihilator. -/
def grid (p : ℕ) (K : AddSubgroup (E → ℤ)) : Set (E → ℤ) :=
  {z | ∀ a ∈ K, reduce E p z ⬝ᵥ reduce E p a = 0}

theorem mem_grid (z : E → ℤ) :
    z ∈ grid p K ↔ ∀ a ∈ K, (p : ℤ) ∣ z ⬝ᵥ a := by
  have eq (a : E → ℤ) : reduce E p z ⬝ᵥ reduce E p a = ((z ⬝ᵥ a : ℤ) : ZMod p) := by
    simp [dotProduct,reduce]
  simp only [grid, Set.mem_ofPred, eq, ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem integral_coords (hk : ∀ a : E → ℤ, p • a ∈ K) {y : E → R}
    (hy : y ∈ dual R K) : ∃ z : E → ℤ, (p : R) • y = embed R z := by
  classical
  have obtain_coord (i : E) : ∃ k : ℤ, (p : R) * y i = (k : R) := by
    obtain ⟨k,he⟩ := hy _ (hk (Pi.single i 1))
    have coord : embed R (p • Pi.single i (1 : ℤ)) = Pi.single i (p : R) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [embed]
      · simp [embed,Pi.single_eq_of_ne hj]
    rw [coord,dotProduct_single,mul_comm] at he
    exact ⟨k,he⟩
  choose z hz using obtain_coord
  exact ⟨z,funext hz⟩

private theorem scale_dot {y : E → R} {z : E → ℤ}
    (he : (p : R) • y = embed R z) (a : E → ℤ) :
    (p : R) * (y ⬝ᵥ embed R a) = ((z ⬝ᵥ a : ℤ) : R) := by
  rw [← smul_eq_mul, ← smul_dotProduct, he]
  simp [dotProduct,embed]

/-- Individual membership in the dual, including integrality of all
scaled coordinates; no basis of K has to be chosen. -/
theorem mem_dual [CharZero R] (hp : 0 < p) (hk : ∀ a : E → ℤ, p • a ∈ K) (y : E → R) :
    y ∈ dual R K ↔ ∃ z ∈ grid p K, (p : R) • y = embed R z := by
  constructor
  · intro hy
    obtain ⟨z,he⟩ := integral_coords hk hy
    refine ⟨z, (mem_grid z).mpr ?_, he⟩
    intro a ha
    obtain ⟨k,hk⟩ := hy a ha
    refine ⟨k,?_⟩
    have eq := (scale_dot he a).symm
    rw [hk] at eq
    exact_mod_cast eq
  · rintro ⟨z,hz,he⟩ a ha
    obtain ⟨k,hk⟩ := (mem_grid z).mp hz a ha
    refine ⟨k,mul_left_cancel₀ (show (p : R) ≠ 0 by exact_mod_cast hp.ne') ?_⟩
    rw [scale_dot he,hk,Int.cast_mul,Int.cast_natCast]

/-- Equality as subsets of the ordinary real coordinate space. -/
theorem dual_eq (hp : 0 < p) (hk : ∀ a : E → ℤ, p • a ∈ K) :
    (fun y : E → ℝ => (p : ℝ) • y) '' dual ℝ K = embed ℝ '' grid p K := by
  ext w
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,he⟩ := (mem_dual hp hk y).mp hy
    exact ⟨z,hz,he.symm⟩
  · rintro ⟨z,hz,rfl⟩
    have he : (p : ℝ) • ((p : ℝ)⁻¹ • embed ℝ z) = embed ℝ z :=
      smul_inv_smul₀ (by exact_mod_cast hp.ne') _
    exact ⟨_,(mem_dual hp hk _).mpr ⟨z,hz,he⟩,he⟩

end ForcedLatticeStages.Dual

namespace ForcedLatticeStages.Example

open Harmonic Averaging MinorBounds FourLines ForcedLatticeStages.Dual

variable {q p : ℕ} [Fact p.Prime] {x : Quad (ZMod p)} {u v : Blocks q → ZMod p}

/-- Every lattice in the fiber has a section containing the p-grid. -/
theorem section_grid (h2 : (2 : ZMod p) ≠ 0) {M} (ok : Fits (target p q) M)
    (a : Blocks q → ℤ) : p • a ∈ sectionAt M := by
  rw [← FromLattice.section_ker, AddMonoidHom.mem_ker, map_nsmul]
  exact killed_by_prime (s := label) (t := other) (u := fun _ => 1) (v := fun _ => 1)
    (fun _ => one_ne_zero) (fun _ => one_ne_zero) (distinct_diagonal h2) ok _

/-- Exact scaled dual equality for the entire observation fiber. -/
theorem scaled_section_dual (h2 : (2 : ZMod p) ≠ 0) {M} (ok : Fits (target p q) M) :
    (fun y : Blocks q → ℝ => (p : ℝ) • y) '' dual ℝ (sectionAt M) =
      embed ℝ '' grid p (sectionAt M) :=
  dual_eq (Fact.out (p := p.Prime)).pos (section_grid h2 ok)

/-- The scaled dual of the section is precisely the integral preimage
of the evaluation code, in the real Euclidean coordinate space. -/
theorem scaled_dual_code (hq : 0 < q) (h2 : (2 : ZMod p) ≠ 0)
    (hx : Distinct x) (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    (fun y : Blocks q → ℝ => (p : ℝ) • y) ''
        dual ℝ (sectionAt (lattice label other u v x)) =
      embed ℝ '' {z | reduce _ p z ∈ (evaluate x label u).range} := by
  rw [scaled_section_dual h2 (realizes h2 hx hu hv)]
  apply congrArg (Set.image (embed ℝ))
  ext z
  exact orthogonal_iff hq hx hu hv _

end ForcedLatticeStages.Example
