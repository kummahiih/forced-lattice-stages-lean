import ForcedLatticeStages.MinorBounds
import ForcedLatticeStages.Averaging
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
Cauchy–Binet in the precise conventions of the minor-counting inequalities.
The key is to compare coefficients in the Weinstein–Aronszajn identity.
-/

namespace ForcedLatticeStages.MinorBounds

open Finset Matrix Polynomial

variable {E : Type*} [LinearOrder E] [Fintype E] {r : ℕ}

private theorem top_coeff (A : Matrix (Fin r) (Fin r) ℤ) :
    (1 + (X : Polynomial ℤ) • A.map C).det.coeff r = A.det := by
  have full : (univ : Finset (Fin r)).powersetCard r = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin r))
  rw [coeff_det_one_add_X_smul_eq_sum_minors, full, sum_singleton]
  let e : (univ : Finset (Fin r)) ≃ Fin r := Equiv.subtypeUnivEquiv (fun _ => mem_univ _)
  exact det_submatrix_equiv_self e A

omit [Fintype E] in
private theorem principal_minor (A : Matrix (Fin r) E ℤ)
    (s : Finset E) (hs : s.card = r) :
    ((Aᵀ * A).submatrix (Subtype.val : s → E) (Subtype.val : s → E)).det =
      (minor A s)^2 := by
  let e := (s.orderIsoOfFin hs).toEquiv
  rw [← det_submatrix_equiv_self e, submatrix_submatrix,
    submatrix_mul _ _ _ id _ Function.bijective_id, det_mul, ← transpose_submatrix,
    det_transpose, minor, dite_eq_left hs, sq]
  rfl

/-- All ranks, including zero and ranks exceeding the number of columns. -/
theorem minorSum_eq_gram (A : Matrix (Fin r) E ℤ) :
    (minorSum A : ℤ) = (A * Aᵀ).det := by
  have h := det_one_add_mul_comm ((X : Polynomial ℤ) • A.map C) (Aᵀ.map C)
  rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul] at h
  rw [← top_coeff, h, coeff_det_one_add_X_smul_eq_sum_minors]
  unfold minorSum nonzeroBases
  rw [sum_filter_of_ne (by intro s _ hne hz; apply hne; simp [hz]), Nat.cast_sum]
  apply sum_congr rfl
  intro s hs
  rw [principal_minor A s (mem_powersetCard.mp hs).2, Nat.cast_pow, Int.natAbs_sq]

end ForcedLatticeStages.MinorBounds


namespace ForcedLatticeStages.Averaging

open Finset Matrix MinorBounds

/-- Order the four classes by the side's local weights. -/
abbrev Blocks (q : ℕ) := Fin q ⊕ Fin (2*q) ⊕ Fin (3*q) ⊕ Fin (3*q)

variable {E : Type*} [LinearOrder E] [Fintype E] {q : ℕ}

def first (e : Blocks q ≃ E) (i : Fin q) := e (.inl i)
def second (e : Blocks q ≃ E) (i : Fin (2*q)) := e (.inr (.inl i))
def third (e : Blocks q ≃ E) (i : Fin (3*q)) := e (.inr (.inr (.inl i)))
def fourth (e : Blocks q ≃ E) (i : Fin (3*q)) := e (.inr (.inr (.inr i)))

omit [LinearOrder E] in
theorem split_sum (e : Blocks q ≃ E) (f : E → ℤ) :
    ∑ i, f i = (∑ i, f (first e i)) + (∑ i, f (second e i)) +
      (∑ i, f (third e i)) + (∑ i, f (fourth e i)) := by
  rw [← e.sum_comp f]
  simp only [Blocks, Fintype.sum_sum_type, first, second, third, fourth, add_assoc]

/-- Evaluate the minor sum of a single row in an arbitrary column order. -/
theorem minorSum_one (e : Blocks q ≃ E) (A : Matrix (Fin 1) E ℤ) :
    (minorSum A : ℤ) = lengthSq
      (fun i => A 0 (first e i)) (fun i => A 0 (second e i))
      (fun i => A 0 (third e i)) (fun i => A 0 (fourth e i)) := by
  rw [minorSum_eq_gram, det_fin_one, mul_apply, split_sum e]
  simp only [lengthSq, transpose_apply, sq]

/-- Two entries of a matrix column. -/
def pair (A : Matrix (Fin 2) E ℤ) (i : E) : ℤ × ℤ := (A 0 i, A 1 i)

/-- Evaluate the minor sum of two rows in an arbitrary column order. -/
theorem minorSum_two (e : Blocks q ≃ E) (A : Matrix (Fin 2) E ℤ) :
    (minorSum A : ℤ) = areaSq
      (fun i => pair A (first e i)) (fun i => pair A (second e i))
      (fun i => pair A (third e i)) (fun i => pair A (fourth e i)) := by
  have symmetry : ∑ i, A 1 i * A 0 i = ∑ i, A 0 i * A 1 i :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [minorSum_eq_gram, det_fin_two]
  simp only [mul_apply, transpose_apply, symmetry]
  rw [split_sum e, split_sum e (fun i => A 1 i * A 1 i), split_sum e (fun i => A 0 i * A 1 i)]
  simp only [areaSq, determinant, block, pair, Prod.fst_add, Prod.snd_add, sq]

end ForcedLatticeStages.Averaging
