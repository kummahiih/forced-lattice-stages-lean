import ForcedLatticeStages.Coordinates
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Reflection symmetry and coordinate spans

Sign changes preserve all labeled section indices. A subspace invariant
under every one-coordinate reflection is the span of a subset of the axes.
-/

namespace ForcedLatticeStages
variable {E : Type} [DecidableEq E]

def reflect (i : E) (x : E → ℝ) (j : E) := if i = j then -x j else x j

def flip (i : E) : (E → ℤ) ≃+ (E → ℤ) where
  toFun x j := if i = j then -x j else x j
  invFun x j := if i = j then -x j else x j
  left_inv x := by ext j; by_cases h : i = j <;> simp [h]
  right_inv x := by ext j; by_cases h : i = j <;> simp [h]
  map_add' x y := by ext j; by_cases h : i = j <;> simp [h,add_comm]

theorem flip_axes (i : E) (A : Set E) :
    (axes A).map (flip i).toAddMonoidHom = axes A := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ j hj
    change (if i = j then -y j else y j) = 0
    simp [hy j hj]
  · intro hx
    refine ⟨(flip i).symm x, ?_, (flip i).apply_symm_apply x⟩
    intro j hj
    change (if i = j then -x j else x j) = 0
    simp [hx j hj]

theorem reflected_reading (i : E) (M : AddSubgroup (E → ℤ)) (A : Set E) :
    (M.map (flip i).toAddMonoidHom).relIndex (axes A) = M.relIndex (axes A) := by
  have h := AddSubgroup.relIndex_map_map_of_injective M (axes A)
    (show Function.Injective (flip i).toAddMonoidHom from (flip i).injective)
  rwa [flip_axes] at h

theorem coordinate_span [Fintype E] (V : Submodule ℝ (E → ℝ))
    (invariant : ∀ i x, x ∈ V → reflect i x ∈ V) :
    ∃ S : Set E, ∀ x, x ∈ V ↔ ∀ i, i ∉ S → x i = 0 := by
  let S : Set E := {i | ∃ x ∈ V, x i ≠ 0}
  refine ⟨S, fun x => ⟨fun hx i h => by_contra fun he => h ⟨x,hx,he⟩, ?_⟩⟩
  intro supp
  rw [← Finset.univ_sum_single x]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ S
  · obtain ⟨y,hy,hn⟩ := hi
    have e : Pi.single i (x i) = (x i / (2 * y i)) • (y - reflect i y) := by
      ext j
      by_cases hj : i = j
      · subst j
        simp only [Pi.single_eq_same, Pi.smul_apply, Pi.sub_apply, reflect, ite_true,
          sub_neg_eq_add, smul_eq_mul, ← two_mul]
        exact (div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hn)).symm
      · simp [reflect, hj]
    rw [e]
    exact V.smul_mem _ (V.sub_mem hy (invariant i y hy))
  · simp [supp i hi]

end ForcedLatticeStages
