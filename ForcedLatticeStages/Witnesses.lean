import ForcedLatticeStages.FullRank

/-!
# Attainment on genuine integer matrices

The scales in the evaluation code may be chosen independently at each
coordinate. The following two witnesses have full row rank over the
rationals and attain the bounds for any ordering within the four classes.
-/

namespace ForcedLatticeStages.Averaging

open Finset MinorBounds Harmonic FourLines

variable {E : Type*} [LinearOrder E] [Fintype E] {q p : ℕ} [Fact p.Prime]
  {color : E → Fin 4} {x : Quad (ZMod p)}

private theorem scalars_ne {K : Type} [Field K] {a b c d : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (i : Fin 4) :
    ![a,b,c,d] i ≠ 0 := by
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-- A row of ones vanishing on just the third class. -/
theorem minorSum_one_witness (hq : 0 < q) (hx : Distinct x)
    (e : Blocks q ≃ E) (labels : Labels e color) :
    ∃ (A : Matrix (Fin 1) E ℤ) (m : E → ZMod p) (u v : Fin 1 → ZMod p),
      (∀ i, m i ≠ 0) ∧
      (∀ i j, (A i j : ZMod p) =
        m j * (u i * (point x (color j)).1 + v i * (point x (color j)).2)) ∧
      (over ℚ A).rank = 1 ∧ minorSum A = 6*q := by
  obtain ⟨t,a,b,c,d,_,ha,hb,hc,hd,ea,eb,ec,ed⟩ := one_witness hx
  let w : Fin 4 → ℤ := ![1,1,0,1]
  let s : Fin 4 → ZMod p := ![a,b,c,d]
  let A : Matrix (Fin 1) E ℤ := Matrix.of (fun _ j => w (color j))
  refine ⟨A, fun j => (s (color j))⁻¹, fun _ => -t.2, fun _ => t.1,
    fun j => inv_ne_zero (scalars_ne ha hb hc hd _), ?_, ?_, ?_⟩
  · have eq (i : Fin 4) : det t (point x i) = s i * w i := by
      fin_cases i
      · exact ea
      · exact eb
      · exact ec
      · exact ed
    intro i j
    rw [show -t.2 * (point x (color j)).1 + t.1 * (point x (color j)).2 =
      det t (point x (color j)) by unfold det; ring, eq,
      inv_mul_cancel_left₀ (scalars_ne ha hb hc hd (color j))]
    rfl
  · have ind : LinearIndependent ℚ (over ℚ A).row := by
      rw [linearIndependent_unique_iff]
      intro h
      have h' := congrFun h (first e ⟨0,hq⟩)
      change (w (color (first e ⟨0,hq⟩)) : ℚ) = 0 at h'
      rw [labels.1] at h'
      exact one_ne_zero ((Int.cast_one (R := ℚ)).symm.trans h')
    exact ind.rank_matrix.trans (Fintype.card_fin _)
  · have h : (minorSum A : ℤ) = 6*(q : ℤ) := by
      rw [minorSum_one e]
      simp only [A, Matrix.of_apply, labels.1, labels.2.1, labels.2.2.1, labels.2.2.2]
      refine (lengthSq_const q (1,1,0,1)).trans ?_
      unfold energy
      ring
    exact_mod_cast h

/-- Repeated diagonal columns realize the lower bound in the harmonic case. -/
theorem minorSum_two_witness (hq : 0 < q) (hx : Distinct x) (hp : HarmonicPair x)
    (e : Blocks q ≃ E) (labels : Labels e color) :
    ∃ (A : Matrix (Fin 2) E ℤ) (m : E → ZMod p) (u v : Fin 2 → ZMod p),
      (∀ i, m i ≠ 0) ∧
      (∀ i j, (A i j : ZMod p) =
        m j * (u i * (point x (color j)).1 + v i * (point x (color j)).2)) ∧
      (over ℚ A).rank = 2 ∧ minorSum A = 35*q^2 := by
  obtain ⟨u,v,a,b,c,d,_,ha,hb,hc,hd,ea,eb,ec,ed⟩ := diagonal_lift hx hp
  let w := point (diagonal ℤ)
  let s : Fin 4 → ZMod p := ![a,b,c,d]
  let A : Matrix (Fin 2) E ℤ :=
    Matrix.of (fun i j => ![(w (color j)).1,(w (color j)).2] i)
  refine ⟨A, fun j => (s (color j))⁻¹, ![u.1,v.1], ![u.2,v.2],
    fun j => inv_ne_zero (scalars_ne ha hb hc hd _), ?_, ?_, ?_⟩
  · have eq (i : Fin 4) : act u v (point x i) =
        (s i * (w i).1, s i * (w i).2) := by
      fin_cases i
      · exact ea
      · exact eb
      · exact ec
      · exact ed
    intro i j
    have hs : s (color j) ≠ 0 := scalars_ne ha hb hc hd _
    fin_cases i
    · change ((w (color j)).1 : ZMod p) =
        (s (color j))⁻¹ * (act u v (point x (color j))).1
      rw [eq]
      exact (inv_mul_cancel_left₀ hs _).symm
    · change ((w (color j)).2 : ZMod p) =
        (s (color j))⁻¹ * (act u v (point x (color j))).2
      rw [eq]
      exact (inv_mul_cancel_left₀ hs _).symm
  · have ind : LinearIndependent ℚ (over ℚ A).row := by
      let i : Fin (3*q) := ⟨0,by omega⟩
      rw [linearIndependent_fin2]
      constructor
      · intro h
        have h' := congrFun h (fourth e i)
        change ((w (color (fourth e i))).2 : ℚ) = 0 at h'
        rw [labels.2.2.2] at h'
        exact one_ne_zero ((Int.cast_one (R := ℚ)).symm.trans h')
      · intro t h
        have h' := congrFun h (third e i)
        change t * ((w (color (third e i))).2 : ℚ) = (w (color (third e i))).1 at h'
        rw [labels.2.2.1] at h'
        change t * ((0 : ℤ) : ℚ) = ((1 : ℤ) : ℚ) at h'
        simp at h'
    exact ind.rank_matrix.trans (Fintype.card_fin _)
  · have h : (minorSum A : ℤ) = 35*(q : ℤ)^2 := by
      rw [minorSum_two e]
      simp only [pair, A, Matrix.of_apply, labels.1, labels.2.1, labels.2.2.1, labels.2.2.2]
      exact (areaSq_const q (diagonal ℤ)).trans (gram_diagonal _)
    exact_mod_cast h

end ForcedLatticeStages.Averaging
