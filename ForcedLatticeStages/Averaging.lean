import ForcedLatticeStages.Harmonic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Averaging over the repeated directions in Sections 7 and 9.

The integer Gram matrix of a block of columns is stored by its three
entries. Replacing the block by copies of one of its columns preserves the
mean contribution linear in that block and drops its internal determinant.
Apply this one block at a time. No probabilistic assumptions on the columns
or on their integer lifts are needed.
-/

namespace ForcedLatticeStages.Averaging

open ForcedLatticeStages.Harmonic Finset

abbrev Gram2 := ℤ × ℤ × ℤ

/-- Entries 11, 12 and 22 of the Gram matrix of two rows. -/
def block {n : ℕ} (f : Fin n → ℤ × ℤ) : Gram2 :=
  (∑ i, (f i).1^2, ∑ i, (f i).1 * (f i).2, ∑ i, (f i).2^2)

def copies (n : ℕ) (z : ℤ × ℤ) : Gram2 :=
  (n * z.1^2, n * (z.1*z.2), n * z.2^2)

def determinant (x : Gram2) : ℤ := x.1 * x.2.2 - x.2.1^2

private theorem expand_sq (u v : ℤ × ℤ) :
    det u v ^ 2 = u.1^2 * v.2^2 + u.2^2 * v.1^2 - (2 * (u.1*u.2)) * (v.1*v.2) := by
  unfold det
  ring

/-- A direct rank-two Gram identity also covers proportional columns. -/
theorem cauchy_binet {n : ℕ} (f : Fin n → ℤ × ℤ) :
    2 * determinant (block f) = ∑ i, ∑ j, det (f i) (f j) ^ 2 := by
  simp only [determinant, block, expand_sq, sum_sub_distrib, sum_add_distrib]
  simp_rw [← mul_sum, ← sum_mul, ← mul_sum]
  ring

theorem block_nonneg {n : ℕ} (f : Fin n → ℤ × ℤ) : 0 ≤ determinant (block f) := by
  have h : 0 ≤ 2 * determinant (block f) := by
    rw [cauchy_binet]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  omega

private theorem expand_copy (n : ℕ) (x : Gram2) (z : ℤ × ℤ) :
    determinant (x + copies n z) = determinant x +
      (n*x.2.2)*z.1^2 + (n*x.1)*z.2^2 - (2*n*x.2.1)*(z.1*z.2) := by
  simp only [determinant, copies, Prod.fst_add, Prod.snd_add]
  ring

/-- The gap between the full determinant and the average is exactly
the within-block determinant. -/
theorem averaging_identity {n : ℕ} (x : Gram2) (f : Fin n → ℤ × ℤ) :
    ∑ i, determinant (x + copies n (f i)) =
      (n : ℤ) * (determinant (x + block f) - determinant (block f)) := by
  simp only [expand_copy]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, determinant, block, Prod.fst_add, Prod.snd_add]
  ring

private def Roundable (F : Gram2 → ℤ) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (x : Gram2) (f : Fin n → ℤ × ℤ) (m : ℤ),
    (∀ i, m ≤ F (x + copies n (f i))) → m ≤ F (x + block f)

private theorem round_determinant : Roundable determinant := by
  intro n hn x f m hm
  have hc := sum_le_sum (s := univ) (fun i _ => hm i)
  rw [averaging_identity, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  have positive : 0 < (n : ℤ) := by omega
  have := le_of_mul_le_mul_left hc positive
  exact this.trans (sub_le_self _ (block_nonneg f))

private theorem round_length : Roundable Prod.fst := by
  intro n hn x f m hm
  have hc := sum_le_sum (s := univ) (fun i _ => hm i)
  simp only [Prod.fst_add, copies, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_add] at hc
  exact le_of_mul_le_mul_left hc (by omega : 0 < (n : ℤ))


private theorem four_blocks {F : Gram2 → ℤ} (hf : Roundable F)
    {r s t u : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (a : Fin r → ℤ × ℤ) (b : Fin s → ℤ × ℤ) (c : Fin t → ℤ × ℤ) (d : Fin u → ℤ × ℤ)
    (m : ℤ)
    (h : ∀ i j k l, m ≤ F (copies r (a i) + copies s (b j) +
      copies t (c k) + copies u (d l))) :
    m ≤ F (block a + block b + block c + block d) := by
  apply hf hu
  intro l
  rw [add_right_comm]
  apply hf ht
  intro k
  rw [add_right_comm (block a) (block b), add_right_comm _ (block b)]
  apply hf hs
  intro j
  rw [add_comm (block a), add_right_comm _ (block a), add_right_comm _ (block a)]
  apply hf hr
  intro i
  exact (h i j k l).trans_eq (congrArg F (by ac_rfl))

section Repeated
variable {q : ℕ}

/-- Squared Euclidean area of the two integer rows across all four blocks. -/
def areaSq (a : Fin q → ℤ × ℤ) (b : Fin (2*q) → ℤ × ℤ)
    (c d : Fin (3*q) → ℤ × ℤ) : ℤ :=
  determinant (block a + block b + block c + block d)

theorem determinant_copies (q : ℕ) (a b c d : ℤ × ℤ) :
    determinant (copies q a + copies (2*q) b + copies (3*q) c + copies (3*q) d) =
      gram q ⟨a,b,c,d⟩ := by
  simp only [gram, copies, Prod.fst_add, Prod.snd_add, Nat.cast_mul, Nat.cast_ofNat,
    determinant]
  ring

/-- Transversal lower estimates yield a lower estimate for arbitrary
integer lifts, with no requirement of literal equality inside a class. -/
theorem rank_two (hq : 0 < q)
    (a : Fin q → ℤ × ℤ) (b : Fin (2*q) → ℤ × ℤ) (c d : Fin (3*q) → ℤ × ℤ)
    (m : ℤ) (h : ∀ i j k l, m ≤ gram q ⟨a i,b j,c k,d l⟩) :
    m ≤ areaSq a b c d := by
  apply four_blocks round_determinant hq (by omega) (by omega) (by omega)
  intro i j k l
  rw [determinant_copies]
  exact h i j k l

/-- Squared length of an integer row across all four blocks. -/
def lengthSq (a : Fin q → ℤ) (b : Fin (2*q) → ℤ) (c d : Fin (3*q) → ℤ) : ℤ :=
  (∑ i, (a i)^2) + (∑ j, (b j)^2) + (∑ k, (c k)^2) + (∑ l, (d l)^2)

theorem rank_one (hq : 0 < q)
    (a : Fin q → ℤ) (b : Fin (2*q) → ℤ) (c d : Fin (3*q) → ℤ)
    (m : ℤ) (h : ∀ i j k l, m ≤ energy q (a i,b j,c k,d l)) :
    m ≤ lengthSq a b c d := by
  apply four_blocks round_length hq (hs := by omega) (ht := by omega) (hu := by omega)
    (fun i => (a i,0)) (fun j => (b j,0)) (fun k => (c k,0)) (fun l => (d l,0))
  intro i j k l
  apply (h i j k l).trans_eq
  simp only [energy, copies, Prod.fst_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

variable {K : Type} [Field K] {x : Quad K}

theorem rank_two_bound (hq : 0 < q) (hx : Distinct x)
    {a : Fin q → ℤ × ℤ} {b : Fin (2*q) → ℤ × ℤ} {c d : Fin (3*q) → ℤ × ℤ}
    (lift : ∀ i j k l, Lift ⟨a i,b j,c k,d l⟩ x) :
    35*(q : ℤ)^2 ≤ areaSq a b c d ∧
    (HarmonicPair x ∨ 38*(q : ℤ)^2 ≤ areaSq a b c d) := by
  refine ⟨rank_two hq a b c d _ (fun i j k l => gram_lower hx (lift i j k l) q), ?_⟩
  by_cases hp : HarmonicPair x
  · exact Or.inl hp
  · right
    apply rank_two hq
    intro i j k l
    exact (lifted_alternative hx (lift i j k l) q).resolve_left (fun h => hp h.2)

theorem rank_one_bound (hq : 0 < q) (hx : Distinct x)
    {a : Fin q → ℤ} {b : Fin (2*q) → ℤ} {c d : Fin (3*q) → ℤ}
    (lift : ∀ i j k l, RankOne x (a i,b j,c k,d l)) :
    6*(q : ℤ) ≤ lengthSq a b c d := by
  apply rank_one hq
  intro i j k l
  exact energy_lower hx (lift i j k l) (by omega)


theorem block_const (n : ℕ) (z : ℤ × ℤ) :
    block (n := n) (fun _ => z) = copies n z := by
  simp [block, copies]

theorem areaSq_const (q : ℕ) (z : Quad ℤ) :
    areaSq (q := q) (fun _ => z.a) (fun _ => z.b) (fun _ => z.c) (fun _ => z.d) =
    gram q z := by
  rw [areaSq, block_const, block_const, block_const, block_const, determinant_copies]

theorem lengthSq_const (q : ℕ) (z : ℤ × ℤ × ℤ × ℤ) :
    lengthSq (q := q) (fun _ => z.1) (fun _ => z.2.1)
      (fun _ => z.2.2.1) (fun _ => z.2.2.2) = energy q z := by
  simp [lengthSq, energy]
  ring


/-- A rank-two block witness is dominated by a single transversal. -/
theorem rank_two_selection (hq : 0 < q)
    {a : Fin q → ℤ × ℤ} {b : Fin (2*q) → ℤ × ℤ} {c d : Fin (3*q) → ℤ × ℤ}
    (lift : ∀ i j k l, Lift ⟨a i,b j,c k,d l⟩ x) :
    ∃ z, Lift z x ∧ gram q z ≤ areaSq a b c d := by
  by_contra! h
  have bad := rank_two hq a b c d (areaSq a b c d + 1)
    (fun i j k l => Int.add_one_le_of_lt (h _ (lift i j k l)))
  omega

/-- A rank-one block witness is dominated by a single transversal. -/
theorem rank_one_selection (hq : 0 < q)
    {a : Fin q → ℤ} {b : Fin (2*q) → ℤ} {c d : Fin (3*q) → ℤ}
    (lift : ∀ i j k l, RankOne x (a i,b j,c k,d l)) :
    ∃ z, RankOne x z ∧ energy q z ≤ lengthSq a b c d := by
  by_contra! h
  have bad := rank_one hq a b c d (lengthSq a b c d + 1)
    (fun i j k l => Int.add_one_le_of_lt (h _ (lift i j k l)))
  omega

/-- Permit a different integer lift at every coordinate. Requiring only that
each transversal have the correct projective data even allows the common
basis change to vary among transversals. Constant repetitions below use a
single change of basis and attain the same minima. -/
def RepeatedScore (q : ℕ) (x : Quad K) (m : ℤ) : Prop :=
  (∃ (a : Fin q → ℤ) (b : Fin (2*q) → ℤ) (c d : Fin (3*q) → ℤ),
    (∀ i j k l, RankOne x (a i,b j,c k,d l)) ∧ lengthSq a b c d ^ 2 = m) ∨
  (∃ (a : Fin q → ℤ × ℤ) (b : Fin (2*q) → ℤ × ℤ) (c d : Fin (3*q) → ℤ × ℤ),
    (∀ i j k l, Lift ⟨a i,b j,c k,d l⟩ x) ∧ areaSq a b c d = m)

theorem repeat_score {m : ℤ} (hm : Score q x m) : RepeatedScore q x m := by
  rcases hm with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
  · exact Or.inl ⟨_,_,_,_,fun _ _ _ _ => hz, congrArg (fun r : ℤ => r^2) (lengthSq_const q z)⟩
  · exact Or.inr ⟨_,_,_,_,fun _ _ _ _ => hz, areaSq_const q z⟩

theorem select_score (hq : 0 < q) (hx : Distinct x)
    {m : ℤ} (hm : RepeatedScore q x m) : ∃ t, Score q x t ∧ t ≤ m := by
  rcases hm with ⟨a,b,c,d,hl,rfl⟩ | ⟨a,b,c,d,hl,rfl⟩
  · obtain ⟨z,hz,he⟩ := rank_one_selection hq hl
    have := energy_lower hx hz (by omega : 0 < (q : ℤ))
    exact ⟨_, Or.inl ⟨z,hz,rfl⟩, by nlinarith⟩
  · obtain ⟨z,hz,he⟩ := rank_two_selection hq hl
    exact ⟨_, Or.inr ⟨z,hz,rfl⟩, he⟩

/-- In particular the *whole* set of lower bounds is unchanged. -/
theorem lower_bounds_iff (hq : 0 < q) (hx : Distinct x) (t : ℤ) :
    (∀ m, RepeatedScore q x m → t ≤ m) ↔ (∀ m, Score q x m → t ≤ m) := by
  constructor
  · exact fun h m hm => h m (repeat_score hm)
  · intro h m hm
    obtain ⟨u,hu,hu'⟩ := select_score hq hx hm
    exact (h u hu).trans hu'

theorem exact_repeated_minimum (hq : 0 < q) (hx : Distinct x) (t : ℤ) :
    IsLeast {m | RepeatedScore q x m} t ↔ IsLeast {m | Score q x m} t := by
  constructor
  · rintro ⟨ht,hl⟩
    obtain ⟨u,hu,hu'⟩ := select_score hq hx ht
    have e : u = t := le_antisymm hu' (hl (repeat_score hu))
    rw [← e]
    exact ⟨hu, fun _ hm => hu'.trans (hl (repeat_score hm))⟩
  · rintro ⟨ht,hl⟩
    refine ⟨repeat_score ht, ?_⟩
    intro m hm
    exact (lower_bounds_iff hq hx t).mpr (fun _ hu => hl hu) m hm

end Repeated

end ForcedLatticeStages.Averaging
