import ForcedLatticeStages.LogTests
import ForcedLatticeStages.Extrema

/-!
# Multiplicative form of the edge optimization

Use the exponential of the first slope as a side factor. The set on each
edge is defined with the actual subgroups retained by that record. No
choice of one representative per isomorphism class is required.
-/

namespace ForcedLatticeStages.Metric

variable {S T : Type} [Fintype S] [Fintype T]
    {m : ℕ} {t : Table (S → ℤ) (T → ℤ)}

noncomputable def factor {E : Type} [Fintype E] (P : (E → ℤ) → Prop) : ℝ :=
  Real.exp (Real.log 2 * firstRate P)

noncomputable def leftFactor (m : ℕ) (K : AddSubgroup (S → ℤ)) :=
  factor (annihilates m K)

noncomputable def rightFactor (P : AddSubgroup (T → ℤ)) := factor (· ∈ P)

theorem product_eq (hm : 0 < m) (K : AddSubgroup (S → ℤ)) (P : AddSubgroup (T → ℤ)) :
    leftFactor m K * rightFactor P =
    m * Real.exp (Real.log 2 * (first P - last m K)) := by
  have two : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  unfold leftFactor rightFactor factor first last
  rw [← Real.exp_add, show (m : ℝ) * Real.exp _ = Real.exp (Real.log m) * Real.exp
    (Real.log 2 * (firstRate (· ∈ P) - (Real.log m / Real.log 2 -
      firstRate (annihilates m K)))) from by rw [Real.exp_log (by exact_mod_cast hm)],
    ← Real.exp_add]
  congr 1
  linarith only [div_mul_cancel₀ (Real.log m) two]

def products (m : ℕ) (t : Table (S → ℤ) (T → ℤ)) : Set ℝ :=
  {z | ∃ M, Fits t M ∧ leftFactor m (sectionAt M) * rightFactor (projected M) = z}

def recordProducts (m : ℕ) (t : Table (S → ℤ) (T → ℤ)) : Set ℝ :=
  {z | ∃ l r, LeftValid t l ∧ RightValid t r ∧ Matches t l r ∧
    ∃ x y, IsLeast (leftFactor m '' leftChoices t l) x ∧
      IsLeast (rightFactor '' rightChoices t r) y ∧ x*y = z}

/-- Taking minima of the two factors record by record gives an attainable
global minimum. The common value is m times two to the minimum gap. -/
theorem product_minimum (hm : 0 < m) (ex : ∃ M, Fits t M) :
    ∃ g, IsLeast (gaps (last m) first t) g ∧
      IsLeast (products m t) (m * Real.exp (Real.log 2 * g)) ∧
      IsLeast (recordProducts m t) (m * Real.exp (Real.log 2 * g)) := by
  obtain ⟨g,hg,he⟩ := minimum_gap (last m) first (finite_fiber t) ex
  have low : ∀ M, Fits t M → m * Real.exp (Real.log 2 * g) ≤
      leftFactor m (sectionAt M) * rightFactor (projected M) := by
    intro M ok
    rw [product_eq hm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (hg.2 ⟨M,ok,rfl⟩) (Real.log_pos (by norm_num)).le)) (Nat.cast_nonneg _)
  obtain ⟨M,hm',hM⟩ := hg.1
  refine ⟨g,hg,⟨⟨M,hm',by rw [product_eq hm,hM]⟩,?_⟩,⟨?_,?_⟩⟩
  · rintro _ ⟨N,ok,rfl⟩
    exact low N ok
  · obtain ⟨_,_,⟨l,r,hl,hr,edge,⟨⟨K,hK,rfl⟩,ha⟩,⟨⟨P,hP,rfl⟩,hb⟩⟩,h⟩ := he.1
    refine ⟨l,r,hl,hr,edge,_,_,⟨⟨K,hK,rfl⟩,?_⟩,⟨⟨P,hP,rfl⟩,?_⟩,by rw [product_eq hm,h]⟩
    · rintro _ ⟨L,hL,rfl⟩
      have hh := ha (show last m L ∈ _ from ⟨L,hL,rfl⟩)
      unfold last at hh
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [hh])
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
    · rintro _ ⟨L,hL,rfl⟩
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb ⟨L,hL,rfl⟩)
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
  · rintro _ ⟨_,_,_,_,edge,_,_,⟨⟨K,hK,rfl⟩,_⟩,⟨⟨P,hP,rfl⟩,_⟩,rfl⟩
    obtain ⟨N,ok,rfl,rfl⟩ := rectangle edge hK hP
    exact low N ok

end ForcedLatticeStages.Metric
