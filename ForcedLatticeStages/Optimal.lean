import ForcedLatticeStages.Copies
import ForcedLatticeStages.Rigidity
import ForcedLatticeStages.Rescale

/-!
# A fixed-rank compression theorem for arbitrary moduli

The admissible integral matrices must contain a coordinatewise unit
rescaling of a prescribed code D in their modular row span. There is no
primality assumption. A nonfree column is one which can be deleted without
lowering rank. Such columns are rigid in a minimizing matrix.
-/

namespace ForcedLatticeStages.Compression
open MinorBounds Rescale

variable {E : Type} [LinearOrder E] [Fintype E] {m r : ℕ}
  {X : Matrix (Fin r) E ℤ} {D : Submodule (ZMod m) (E → ZMod m)} {i j : E}

def Nonfree (X : Matrix (Fin r) E ℤ) (i : E) : Prop :=
  ∃ B ∈ nonzeroBases X, i ∉ B

structure Optimal (D : Submodule (ZMod m) (E → ZMod m)) (X : Matrix (Fin r) E ℤ) : Prop where
  full : (over ℚ X).rank = r
  code : D ≤ residues m X
  min : ∀ (Y : Matrix (Fin r) E ℤ) (u : E → (ZMod m)ˣ), (over ℚ Y).rank = r →
    D.map (diagonal u).toLinearMap ≤ residues m Y →
    (X * X.transpose).det ≤ (Y * Y.transpose).det

theorem Nonfree.retains (hi : Nonfree X i) (z : Fin r → ℤ) :
    (over ℚ (X.updateCol i z)).rank = r := by
  obtain ⟨B,hB,out⟩ := hi
  apply Exchange.full_of_basis (B := B)
  rw [nonzeroBases, Finset.mem_filter] at hB ⊢
  refine ⟨hB.1, ?_⟩
  have eq : minor (X.updateCol i z) B = minor X B := by
    unfold minor
    split
    next card =>
      congr 1
      ext a b
      change X.updateCol i z a (B.orderEmbOfFin card b) = _
      apply Matrix.updateCol_ne
      intro he
      exact out (he ▸ (B.orderIsoOfFin card b).property)
    next => rfl
  rw [eq]
  exact hB.2

theorem Optimal.vanish (h : Optimal D X) (hi : Nonfree X i)
    (hz : ∀ w ∈ D, w i = 0) : X.col i = 0 := by
  by_contra nz
  have eq : (diagonal (fun _ : E => (1 : (ZMod m)ˣ))).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro w
    funext k
    change (↑(1 : (ZMod m)ˣ) : ZMod m) * w k = w k
    simp
  apply (Rigidity.gram_zero_lt h.full nz).not_ge
  apply h.min _ (fun _ => 1) (hi.retains _)
  rw [eq,Submodule.map_id]
  exact zero_column h.code i hz

/-- All members of the same unit class that are nonfree have identical
columns up to sign. This includes the case where both columns vanish. -/
theorem Optimal.sign (h : Optimal D X) (hi : Nonfree X i) (hj : Nonfree X j)
    (u : (ZMod m)ˣ) (hu : ∀ w ∈ D, w i = u * w j) :
    X.col i = X.col j ∨ X.col i = -X.col j := by
  have inv : ∀ w ∈ D, w j = ↑u⁻¹ * w i := by
    intro w hw
    rw [hu w hw, Units.inv_mul_cancel_left]
  have low := h.min _ _ (hi.retains _) (copy_column h.code i j u hu)
  have high := h.min _ _ (hj.retains _) (copy_column h.code j i u⁻¹ inv)
  exact sign_of_two_copies X h.full low high

end ForcedLatticeStages.Compression
