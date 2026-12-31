import ForcedLatticeStages.FirstSlope
import ForcedLatticeStages.Dual

/-!
# Real volumes and slopes before and after scaling

For rows in the dual of a section containing the p-grid, multiplication
by p supplies integral rows. The Gram determinant changes by p^(2r), so
each positive-rank slope changes by exactly the base-two logarithm of p.
-/

namespace ForcedLatticeStages.Metric

open Matrix MinorBounds

variable {E : Type*} [Fintype E] {p r : ℕ} {A : Matrix (Fin r) E ℤ} {B : Matrix (Fin r) E ℝ}

/-- The real Gram determinant calculates the same squared volume. -/
theorem real_gram (A : Matrix (Fin r) E ℤ) :
    (over ℝ A * (over ℝ A)ᵀ).det = (volumeSq A : ℝ) := by
  unfold over
  rw [← Matrix.transpose_map, ← Matrix.map_mul]
  change ((Int.castRingHom ℝ).mapMatrix (A * Aᵀ)).det = _
  rw [← RingHom.map_det, ← volumeSq_cast]
  simp

/-- All ranks are allowed, including zero and singular row systems. -/
theorem scaled_gram (he : (p : ℝ) • B = over ℝ A) :
    (p : ℝ)^(2*r) * (B * Bᵀ).det = (volumeSq A : ℝ) := by
  rw [← real_gram, ← he, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.det_smul, Fintype.card_fin, pow_mul, sq]

theorem scaled_minorSum [LinearOrder E] (he : (p : ℝ) • B = over ℝ A) :
    (p : ℝ)^(2*r) * (B * Bᵀ).det = (minorSum A : ℝ) := by
  rw [scaled_gram he, volumeSq_eq_minorSum]

/-- Recover the unscaled base-two slope from an integral trial. -/
theorem scaled_slope (hr : 0 < r) (hp : 0 < p) (full : (over ℚ A).rank = r)
    (he : (p : ℝ) • B = over ℝ A) :
    Real.log (B * Bᵀ).det / (2 * (r : ℝ) * Real.log 2) =
      slope A - Real.log p / Real.log 2 := by
  have hn : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hc : 2 * (r : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hr.ne')
  have hv : (B * Bᵀ).det ≠ 0 := by
    intro hz
    have eq := scaled_gram he
    rw [hz,mul_zero] at eq
    exact (show (0 : ℝ) < volumeSq A by exact_mod_cast volumeSq_pos full).ne eq
  rw [slope, ← scaled_gram he, Real.log_mul (pow_ne_zero _ hn) hv, Real.log_pow,
    ← mul_div_mul_left (Real.log p) (Real.log 2) hc, ← sub_div, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The matrix form of the p-grid dual identity, before imposing rank. -/
theorem dual_rows_iff {S : Type} [Fintype S] {K : AddSubgroup (S → ℤ)}
    (hp : 0 < p) (hk : ∀ a : S → ℤ, p • a ∈ K) (B : Matrix (Fin r) S ℝ) :
    (∀ i, B.row i ∈ Dual.dual ℝ K) ↔
      ∃ A : Matrix (Fin r) S ℤ, (∀ i, A.row i ∈ Dual.grid p K) ∧
        (p : ℝ) • B = over ℝ A := by
  constructor
  · intro h
    choose z hz he using fun i => (Dual.mem_dual hp hk _).mp (h i)
    exact ⟨Matrix.of z,hz,Matrix.ext fun i j => congrFun (he i) j⟩
  · rintro ⟨A,hA,he⟩ i
    exact (Dual.mem_dual hp hk _).mpr ⟨A.row i,hA i,funext fun j => congrFun (congrArg
      (fun C : Matrix (Fin r) S ℝ => C.row i) he) j⟩

end ForcedLatticeStages.Metric
