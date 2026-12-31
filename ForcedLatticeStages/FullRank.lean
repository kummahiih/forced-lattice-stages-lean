import ForcedLatticeStages.CauchyBinet

/-!
# Full modular rank in the four-direction example

Here the rows of an arbitrary integer matrix reduce to codewords. At full
row rank modulo the prime, any choice of one column of each color gives
a projective lift. This allows the averaging bounds to apply directly to
the sum of squared maximal minors.
-/

namespace ForcedLatticeStages.Averaging

open Finset MinorBounds Harmonic FourLines

variable {E : Type*} {q p r : ℕ} [Fact p.Prime] {color : E → Fin 4}
  {x : Quad (ZMod p)} {m : E → ZMod p}

/-- Order the four classes according to the weights on this side of the cut. -/
def Labels (e : Blocks q ≃ E) (color : E → Fin 4) : Prop :=
  (∀ i, color (first e i) = 0) ∧ (∀ i, color (second e i) = 1) ∧
  (∀ i, color (third e i) = 2) ∧ (∀ i, color (fourth e i) = 3)

theorem words_le_evaluate (A : Matrix (Fin r) E ℤ) (x : Quad (ZMod p))
    (color : E → Fin 4) (m : E → ZMod p) (u v : Fin r → ZMod p)
    (hX : ∀ i j, (A i j : ZMod p) =
      m j * (u i * (point x (color j)).1 + v i * (point x (color j)).2)) :
    words (over (ZMod p) A) ≤ (evaluate x color m).range := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨(u i,v i),funext (fun j => (hX i j).symm)⟩

variable [Fintype E]

theorem blocks_card (e : Blocks q ≃ E) : Fintype.card E = 9*q := by
  rw [← Fintype.card_congr e]
  simp only [Blocks, Fintype.card_sum, Fintype.card_fin]
  omega

theorem labels_freq (e : Blocks q ≃ E) (labels : Labels e color) :
    ∀ c, (univ.filter fun i => color i = c).card ≤ 3*q := by
  intro c
  obtain ⟨ha,hb,hc,hd⟩ := labels
  unfold first at ha
  unfold second at hb
  unfold third at hc
  unfold fourth at hd
  rw [card_filter, ← e.sum_comp]
  simp only [Blocks, Fintype.sum_sum_type, ha, hb, hc, hd, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]
  fin_cases c <;> norm_num <;> omega

private theorem coefficients (A : Matrix (Fin r) E ℤ)
    (code : words (over (ZMod p) A) ≤ (evaluate x color m).range)
    (full : (over (ZMod p) A).rank = r) :
    ∃ z : Fin r → ZMod p × ZMod p, LinearIndependent (ZMod p) z ∧
      ∀ i j, (A i j : ZMod p) = m j *
        ((z i).1 * (point x (color j)).1 + (z i).2 * (point x (color j)).2) := by
  let R := over (ZMod p) A
  have coeff : ∀ i, ∃ t, evaluate x color m t = R.row i :=
    fun i => code (Submodule.subset_span ⟨i,rfl⟩)
  choose z hz using coeff
  refine ⟨z, ?_, fun i j => congrFun (hz i).symm j⟩
  apply LinearIndependent.of_comp (evaluate x color m)
  rw [show evaluate x color m ∘ z = R.row from funext hz,
    linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank]
  exact (R.rank_eq_finrank_span_row.symm.trans full).symm

private theorem det_coefficients {K : Type} [Field K] {z : Fin 2 → K × K}
    (ind : LinearIndependent K z) : det (z 0) (z 1) ≠ 0 := by
  intro h
  unfold det at h
  have a : (z 1).1 = 0 := by
    refine Fintype.linearIndependent_iff.mp ind ![(z 1).1, -(z 0).1] ?_ 0
    rw [Fin.sum_univ_two]
    apply Prod.ext
    · simp
      ring
    · simp
      linear_combination -h
  have b : (z 1).2 = 0 := by
    refine Fintype.linearIndependent_iff.mp ind ![(z 1).2, -(z 0).2] ?_ 0
    rw [Fin.sum_univ_two]
    apply Prod.ext
    · simp
      linear_combination h
    · simp
      ring
  exact ind.ne_zero 1 (Prod.ext a b)

variable [LinearOrder E]

/-- Every single-row matrix with full modular rank costs at least 6q. -/
theorem minorSum_one_bound (hq : 0 < q) (hx : Distinct x) (hm : ∀ i, m i ≠ 0)
    (e : Blocks q ≃ E) (labels : Labels e color) (A : Matrix (Fin 1) E ℤ)
    (code : words (over (ZMod p) A) ≤ (evaluate x color m).range)
    (full : (over (ZMod p) A).rank = 1) : 6*q ≤ minorSum A := by
  obtain ⟨z,ind,hz⟩ := coefficients A code full
  have hn : ((z 0).2, -(z 0).1) ≠ (0,0) := by
    intro he
    apply ind.ne_zero 0
    simp only [Prod.mk.injEq, neg_eq_zero] at he
    exact Prod.ext he.2 he.1
  have hv (i : E) : det ((z 0).2, -(z 0).1) (point x (color i)) = (m i)⁻¹ * A 0 i := by
    rw [hz, inv_mul_cancel_left₀ (hm i)]
    unfold det
    ring
  have h : 6*(q : ℤ) ≤ (minorSum A : ℤ) := by
    rw [minorSum_one e]
    apply rank_one_bound hq hx
    intro i j k l
    refine ⟨_,_,_,_,_,hn,inv_ne_zero (hm (first e i)),inv_ne_zero (hm (second e j)),
      inv_ne_zero (hm (third e k)),inv_ne_zero (hm (fourth e l)),?_,?_,?_,?_⟩
    · have hi := hv (first e i)
      rw [labels.1 i] at hi
      exact hi
    · have hi := hv (second e j)
      rw [labels.2.1 j] at hi
      exact hi
    · have hi := hv (third e k)
      rw [labels.2.2.1 k] at hi
      exact hi
    · have hi := hv (fourth e l)
      rw [labels.2.2.2 l] at hi
      exact hi
  exact_mod_cast h

/-- Two full-rank rows satisfy the sharp 35 bound with strict slack unless
the two light classes form one half of a harmonic pairing. -/
theorem minorSum_two_bound (hq : 0 < q) (hx : Distinct x) (hm : ∀ i, m i ≠ 0)
    (e : Blocks q ≃ E) (labels : Labels e color) (A : Matrix (Fin 2) E ℤ)
    (code : words (over (ZMod p) A) ≤ (evaluate x color m).range)
    (full : (over (ZMod p) A).rank = 2) :
    35*q^2 ≤ minorSum A ∧ (HarmonicPair x ∨ 38*q^2 ≤ minorSum A) := by
  obtain ⟨z,ind,hz⟩ := coefficients A code full
  have hv (i : E) : act (z 0) (z 1) (point x (color i)) =
      ((m i)⁻¹ * (pair A i).1, (m i)⁻¹ * (pair A i).2) := by
    unfold pair
    simp only [hz, inv_mul_cancel_left₀ (hm i)]
    rfl
  have h : 35*(q : ℤ)^2 ≤ (minorSum A : ℤ) ∧
      (HarmonicPair x ∨ 38*(q : ℤ)^2 ≤ (minorSum A : ℤ)) := by
    rw [minorSum_two e]
    apply rank_two_bound hq hx
    intro i j k l
    refine ⟨_,_,_,_,_,_,det_coefficients ind,inv_ne_zero (hm (first e i)),
      inv_ne_zero (hm (second e j)),inv_ne_zero (hm (third e k)),inv_ne_zero (hm (fourth e l)),
      ?_,?_,?_,?_⟩
    · have hi := hv (first e i)
      rw [labels.1 i] at hi
      exact hi
    · have hi := hv (second e j)
      rw [labels.2.1 j] at hi
      exact hi
    · have hi := hv (third e k)
      rw [labels.2.2.1 k] at hi
      exact hi
    · have hi := hv (fourth e l)
      rw [labels.2.2.2 l] at hi
      exact hi
  exact_mod_cast h

end ForcedLatticeStages.Averaging
