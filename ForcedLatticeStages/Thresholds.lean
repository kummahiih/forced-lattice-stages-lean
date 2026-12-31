import ForcedLatticeStages.AllRanks
import ForcedLatticeStages.Witnesses

/-!
# Sharp joint and separate tests for arbitrary integral trials

The threshold compares the product of two normalized volumes with p.
All powers belong to ℕ. Equality at the threshold fails the strict test.
-/

namespace ForcedLatticeStages.Example
open Averaging Harmonic MinorBounds

variable {E : Type} [Fintype E] [LinearOrder E] {p q r s : ℕ} [Fact p.Prime]
    {x y : Quad (ZMod p)} {e : Blocks q ≃ E}

/-- Attainment by genuine integral matrices. This direction needs no size hypothesis. -/
theorem attains (e : Blocks q ≃ E) (hq : 0 < q) (hx : Distinct x) :
    ∃ (r : ℕ) (u : E → ZMod p) (A : Matrix (Fin r) E ℤ),
      Trial e x u A ∧ minorSum A ^ 2 = value q x ^ r := by
  by_cases h : HarmonicPair x
  · obtain ⟨A,m,u,v,hm,hA,full,vol⟩ := minorSum_two_witness hq hx h e (labels e)
    exact ⟨2,m,A,⟨by decide, hm, full, code_of_rows A x (color e) m u v hA⟩,
      by rw [vol, value_harmonic q h]⟩
  · obtain ⟨A,m,u,v,hm,hA,full,vol⟩ := minorSum_one_witness hq hx e (labels e)
    exact ⟨1,m,A,⟨by decide, hm, full, code_of_rows A x (color e) m u v hA⟩,
      by rw [vol, value_other q h]; ring⟩

def Clears (p : ℕ) (A : Matrix (Fin r) E ℤ) (B : Matrix (Fin s) E ℤ) : Prop :=
  (p^4)^(r*s) < (minorSum A ^ 2)^s * (minorSum B ^ 2)^r

def Pass (e : Blocks q ≃ E) (x y : Quad (ZMod p)) : Prop :=
  ∀ {r s : ℕ} {u v : E → ZMod p} {A : Matrix (Fin r) E ℤ} {B : Matrix (Fin s) E ℤ},
    Trial e x u A → Trial e y.swap v B → Clears p A B

def Joint (p : ℕ) [Fact p.Prime] (e : Blocks q ≃ E) : Prop :=
  ∀ x : Quad (ZMod p), Distinct x → Pass e x x

def Separate (p : ℕ) [Fact p.Prime] (e : Blocks q ≃ E) : Prop :=
  ∀ x y : Quad (ZMod p), Distinct x → Distinct y → Pass e x y

theorem pass_iff (e : Blocks q ≃ E) (hq : 0 < q) (hx : Distinct x) (hy : Distinct y)
    (large : 24*q ≤ p^2) :
    Pass e x y ↔ p^4 < value q x * value q y.swap := by
  constructor
  · intro test
    obtain ⟨r,u,A,ha,va⟩ := attains e hq hx
    obtain ⟨s,v,B,hb,vb⟩ := attains e hq hy.swap
    have h := test ha hb
    unfold Clears at h
    rw [va, vb, ← pow_mul (value q x), ← pow_mul (value q y.swap), mul_comm s r, ← mul_pow] at h
    exact lt_of_not_ge (fun bad => h.not_ge (Nat.pow_le_pow_left bad _))
  · intro h r s u v A B ha hb
    have lt := Nat.pow_lt_pow_left h (Nat.mul_pos ha.pos hb.pos).ne'
    rw [mul_pow, pow_mul, mul_comm r s, pow_mul] at lt
    unfold Clears
    apply lt_of_lt_of_le _ (Nat.mul_le_mul (Nat.pow_le_pow_left (ha.lower hq hx large) s)
      (Nat.pow_le_pow_left (hb.lower hq hy.swap large) r))
    simpa only [← pow_mul, mul_assoc, mul_comm s r] using lt

theorem pass_small (e : Blocks q ≃ E) (hq : 0 < q) (hx : Distinct x) (hy : Distinct y)
    (hp : 5 ≤ p) (small : p^2 < 24*q) : Pass e x y := by
  intro r s u v A B ha hb
  have a := Nat.pow_lt_pow_left (ha.small hq hx hp small) hb.pos.ne'
  have b := Nat.pow_lt_pow_left (hb.small hq hy.swap hp small) ha.pos.ne'
  unfold Clears
  apply lt_of_eq_of_lt _ (Nat.mul_lt_mul_of_lt_of_lt a b)
  rw [← pow_mul (p^2), ← pow_mul (p^2), mul_comm s r, ← mul_pow,
    show p^2 * p^2 = p^4 by ring]

omit [Fact p.Prime] in
private theorem small_products (hp : 5 ≤ p) (small : p^2 < 24*q) :
    p^4 < 1225*q^4 ∧ p^4 < 1260*q^4 := by
  have h := Nat.pow_lt_pow_left (small_cutoff hp small) (by decide : 2 ≠ 0)
  rw [show (p^2)^2 = p^4 by ring, show (35*q^2)^2 = 1225*q^4 by ring] at h
  exact ⟨h,h.trans_le (Nat.mul_le_mul_right _ (by decide))⟩

theorem joint_iff (e : Blocks q ≃ E) (hq : 0 < q) (hp : 5 ≤ p)
    (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) :
    Joint p e ↔ p^4 < 1260*q^4 := by
  rcases le_or_gt (24*q) (p^2) with large|small
  · constructor
    · intro test
      have h := distinct_diagonal h2
      have t := (pass_iff e hq h h large).mp (test _ h)
      rw [value_harmonic q harmonic_diagonal, value_other q
        (incompatible h3 h harmonic_diagonal)] at t
      exact t.trans_eq (by ring)
    · intro lt x hx
      exact (pass_iff e hq hx hx large).mpr (lt.trans_le (product h3 hx q))
  · exact iff_of_true (fun _ hx => pass_small e hq hx hx hp small) (small_products hp small).2

theorem separate_iff (e : Blocks q ≃ E) (hq : 0 < q) (hp : 5 ≤ p)
    (h2 : (2 : ZMod p) ≠ 0) :
    Separate p e ↔ p^4 < 1225*q^4 := by
  rcases le_or_gt (24*q) (p^2) with large|small
  · constructor
    · intro test
      have h := distinct_diagonal h2
      have t := (pass_iff e hq h h.swap large).mp (test _ _ h h.swap)
      rw [Quad.swap_swap, value_harmonic q harmonic_diagonal] at t
      exact t.trans_eq (by ring)
    · intro lt x y hx hy
      apply (pass_iff e hq hx hy large).mpr
      exact lt.trans_le ((show 1225*q^4 = 35*q^2 * (35*q^2) by ring).le.trans
        (Nat.mul_le_mul (value_bounds q x).1 (value_bounds q y.swap).1))
  · exact iff_of_true (fun _ _ hx hy => pass_small e hq hx hy hp small)
      (small_products hp small).1

local instance : Fact (Nat.Prime 83) := ⟨by decide⟩

theorem strict_83 (e : Blocks 14 ≃ E) : Joint 83 e ∧ ¬ Separate 83 e := by
  have h2 : (2 : ZMod 83) ≠ 0 := by decide
  have h3 : (3 : ZMod 83) ≠ 0 := by decide
  rw [joint_iff e (by decide) (by decide) h2 h3, separate_iff e (by decide) (by decide) h2]
  decide

end ForcedLatticeStages.Example
