import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The four labeled directions in §9, the weighted Gram calculation, and the
incompatible harmonic equalities. Work over an arbitrary field for the
directions, and over the integers for the Euclidean lift. All comparisons
are made before taking fourth roots.
-/

namespace ForcedLatticeStages.Harmonic

/-- Four labeled plane columns. -/
structure Quad (R : Type) where
  a : R × R
  b : R × R
  c : R × R
  d : R × R

/-- Order the labels by the weights on the other side of the cut. -/
def Quad.swap {R : Type} (x : Quad R) : Quad R := ⟨x.a, x.c, x.b, x.d⟩

@[simp] theorem Quad.swap_swap {R : Type} (x : Quad R) : x.swap.swap = x := rfl

section Ring
variable {R : Type} [CommRing R]

def det (x y : R × R) := x.1 * y.2 - x.2 * y.1

def Distinct (x : Quad R) : Prop :=
  det x.a x.b ≠ 0 ∧ det x.a x.c ≠ 0 ∧ det x.a x.d ≠ 0 ∧
  det x.b x.c ≠ 0 ∧ det x.b x.d ≠ 0 ∧ det x.c x.d ≠ 0

/-- Cross-multiplied harmonic equation for the partition 12 | 34. -/
def HarmonicPair (x : Quad R) : Prop :=
  det x.a x.c * det x.b x.d + det x.a x.d * det x.b x.c = 0

theorem det_flip (u v : R × R) : det v u = -det u v := by
  unfold det
  ring

theorem Distinct.swap {x : Quad R} (h : Distinct x) : Distinct x.swap := by
  exact ⟨h.2.1, h.1, h.2.2.1, by
    change det x.c x.b ≠ 0
    rw [det_flip x.b x.c]
    exact neg_ne_zero.mpr h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

theorem plucker (x : Quad R) :
    det x.a x.b * det x.c x.d - det x.a x.c * det x.b x.d +
    det x.a x.d * det x.b x.c = 0 := by
  unfold det
  ring

/-- Three times a nonzero product would vanish if both pairings were harmonic. -/
theorem incompatible [IsDomain R] (h3 : (3 : R) ≠ 0) {x : Quad R} (h : Distinct x)
    (hx : HarmonicPair x) (hy : HarmonicPair x.swap) : False := by
  change det x.a x.b * det x.c x.d + det x.a x.d * det x.c x.b = 0 at hy
  rw [det_flip x.b x.c] at hy
  unfold HarmonicPair at hx
  apply mul_ne_zero h3 (mul_ne_zero h.2.2.1 h.2.2.2.1)
  linear_combination plucker x + hx - hy

end Ring

/-- The diagonal example in the paper. -/
def diagonal (R : Type) [Ring R] : Quad R := ⟨(1,1), (1,-1), (1,0), (0,1)⟩

theorem distinct_diagonal {R : Type} [CommRing R] [Nontrivial R]
    (h2 : (2 : R) ≠ 0) : Distinct (diagonal R) := by
  have h : (-1 : R) - 1 ≠ 0 := by
    rw [show (-1 : R) - 1 = -2 by ring]
    exact neg_ne_zero.mpr h2
  simp [Distinct, diagonal, det, h]

theorem harmonic_diagonal {R : Type} [CommRing R] : HarmonicPair (diagonal R) := by
  simp [HarmonicPair, diagonal, det]

section Integral

/-- Determinant of the Gram matrix Z diag(q,2q,3q,3q) Zᵀ. -/
def gram (q : ℤ) (x : Quad ℤ) : ℤ :=
  (q * x.a.1^2 + 2*q * x.b.1^2 + 3*q * x.c.1^2 + 3*q * x.d.1^2) *
  (q * x.a.2^2 + 2*q * x.b.2^2 + 3*q * x.c.2^2 + 3*q * x.d.2^2) -
  (q*x.a.1*x.a.2 + 2*q*x.b.1*x.b.2 + 3*q*x.c.1*x.c.2 + 3*q*x.d.1*x.d.2)^2

/-- Rank-two Cauchy–Binet expansion with the four prescribed weights. -/
theorem gram_expansion (q : ℤ) (x : Quad ℤ) :
    gram q x = q^2 * (2 * det x.a x.b ^ 2 + 3 * det x.a x.c ^ 2 +
      3 * det x.a x.d ^ 2 + 6 * det x.b x.c ^ 2 +
      6 * det x.b x.d ^ 2 + 9 * det x.c x.d ^ 2) := by
  unfold gram det
  ring

theorem gram_diagonal (q : ℤ) : gram q (diagonal ℤ) = 35*q^2 := by
  simp only [gram, diagonal]
  ring

private theorem sq_jump {a : ℤ} (ha : a ≠ 0) : a^2 = 1 ∨ 4 ≤ a^2 := by
  have h : a = 1 ∨ a = -1 ∨ 2 ≤ a ∨ a ≤ -2 := by omega
  rcases h with rfl | rfl | h | h
  · left; rfl
  · left; rfl
  · right; nlinarith
  · right; nlinarith

/-- If all minors except the light pair have absolute value one, Plücker
forces harmonicity and the remaining minor has absolute value two. -/
private theorem light_pair {x : Quad ℤ} (h : Distinct x)
    (hac : det x.a x.c ^ 2 = 1) (had : det x.a x.d ^ 2 = 1)
    (hbc : det x.b x.c ^ 2 = 1) (hbd : det x.b x.d ^ 2 = 1)
    (hcd : det x.c x.d ^ 2 = 1) :
    HarmonicPair x ∧ det x.a x.b ^ 2 = 4 := by
  have hb : (det x.a x.c * det x.b x.d)^2 = 1 := by rw [mul_pow, hac, hbd, one_mul]
  have hc : (det x.a x.d * det x.b x.c)^2 = 1 := by rw [mul_pow, had, hbc, one_mul]
  have hn : det x.a x.c * det x.b x.d - det x.a x.d * det x.b x.c ≠ 0 := by
    rw [show det x.a x.c * det x.b x.d - det x.a x.d * det x.b x.c =
      det x.a x.b * det x.c x.d by linarith [plucker x]]
    exact mul_ne_zero h.1 h.2.2.2.2.2
  have hp : HarmonicPair x := by
    apply (mul_eq_zero.mp (show
        (det x.a x.c * det x.b x.d - det x.a x.d * det x.b x.c) *
        (det x.a x.c * det x.b x.d + det x.a x.d * det x.b x.c) = 0 by
          linear_combination hb - hc)).resolve_left hn
  refine ⟨hp, ?_⟩
  unfold HarmonicPair at hp
  have he : det x.a x.b * det x.c x.d = 2 * (det x.a x.c * det x.b x.d) := by
    linarith [plucker x]
  have hs := congrArg (fun z : ℤ => z^2) he
  rw [mul_pow, hcd, mul_one, mul_pow, hb, mul_one] at hs
  exact hs

/-- The strict alternative in §9. The right branch is already larger
than the fourth power of the competing rank-one length. -/
theorem gram_alternative {x : Quad ℤ} (h : Distinct x) (q : ℤ) :
    (gram q x = 35*q^2 ∧ HarmonicPair x) ∨ 38*q^2 ≤ gram q x := by
  have hab := sq_jump h.1
  have hac := sq_jump h.2.1
  have had := sq_jump h.2.2.1
  have hbc := sq_jump h.2.2.2.1
  have hbd := sq_jump h.2.2.2.2.1
  have hcd := sq_jump h.2.2.2.2.2
  by_cases small : det x.a x.c^2 = 1 ∧ det x.a x.d^2 = 1 ∧ det x.b x.c^2 = 1 ∧
      det x.b x.d^2 = 1 ∧ det x.c x.d^2 = 1
  · obtain ⟨a,b,c,d,e⟩ := small
    obtain ⟨hp,hfour⟩ := light_pair h a b c d e
    left
    refine ⟨?_, hp⟩
    rw [gram_expansion, hfour, a, b, c, d, e]
    ring
  · right
    rw [gram_expansion, mul_comm 38]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    omega

end Integral


section Field
variable {K : Type} [Field K]

/-- Matrix with rows u, v applied to a column. -/
def act (u v x : K × K) : K × K :=
  (u.1*x.1 + u.2*x.2, v.1*x.1 + v.2*x.2)

/-- A projective lift of the directions of x. The same invertible map
acts on all labels, with independent nonzero column scalings. -/
def Lift (z : Quad ℤ) (x : Quad K) : Prop :=
  ∃ (u v : K × K) (a b c d : K), det u v ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
    act u v x.a = (a * z.a.1, a * z.a.2) ∧
    act u v x.b = (b * z.b.1, b * z.b.2) ∧
    act u v x.c = (c * z.c.1, c * z.c.2) ∧
    act u v x.d = (d * z.d.1, d * z.d.2)

private theorem scale_det {u v x y : K × K} {A B : ℤ × ℤ} {a b : K}
    (hx : act u v x = (a * A.1, a * A.2)) (hy : act u v y = (b * B.1, b * B.2)) :
    det u v * det x y = a*b*(↑(det A B : ℤ) : K) := by
  calc
    _ = det (act u v x) (act u v y) := by unfold act det; ring
    _ = _ := by
      rw [hx, hy]
      simp only [det, Int.cast_sub, Int.cast_mul]
      ring

private theorem scale_nonzero {u v x y : K × K} {A B : ℤ × ℤ} {a b : K}
    (huv : det u v ≠ 0) (hxy : det x y ≠ 0)
    (hx : act u v x = (a * A.1, a * A.2)) (hy : act u v y = (b * B.1, b * B.2)) :
    det A B ≠ 0 := by
  intro h
  apply mul_ne_zero huv hxy
  rw [scale_det hx hy, h, Int.cast_zero, mul_zero]

/-- Distinct directions after reduction preclude a zero integral minor. -/
theorem Lift.distinct {x : Quad K} {z : Quad ℤ} (hz : Lift z x) (h : Distinct x) :
    Distinct z := by
  obtain ⟨_,_,_,_,_,_,huv,_,_,_,_,ha,hb,hc,hd⟩ := hz
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := h
  exact ⟨scale_nonzero huv hab ha hb, scale_nonzero huv hac ha hc, scale_nonzero huv had ha hd,
    scale_nonzero huv hbc hb hc, scale_nonzero huv hbd hb hd, scale_nonzero huv hcd hc hd⟩

/-- The cross-multiplied harmonic equation survives the chosen projectivity
and independent reductions of its four columns. -/
theorem Lift.harmonic {x : Quad K} {z : Quad ℤ} (hz : Lift z x) (h : HarmonicPair z) :
    HarmonicPair x := by
  obtain ⟨u,v,a,b,c,d,huv,_,_,_,_,ha,hb,hc,hd⟩ := hz
  unfold HarmonicPair at h ⊢
  apply (mul_eq_zero.mp (show det u v ^ 2 *
    (det x.a x.c * det x.b x.d + det x.a x.d * det x.b x.c) = 0 by
      calc
        _ = (det u v * det x.a x.c) * (det u v * det x.b x.d) +
            (det u v * det x.a x.d) * (det u v * det x.b x.c) := by ring
        _ = a*b*c*d*(↑(det z.a z.c * det z.b z.d + det z.a z.d * det z.b z.c) : K) := by
          rw [scale_det ha hc, scale_det hb hd, scale_det ha hd, scale_det hb hc]
          simp only [Int.cast_add, Int.cast_mul]
          ring
        _ = 0 := by rw [h, Int.cast_zero, mul_zero])).resolve_left (pow_ne_zero _ huv)

/-- Any harmonic configuration permits the integral diagonal example,
by the linear map sending c and d to the axes and a to the first diagonal. -/
theorem diagonal_lift {x : Quad K} (h : Distinct x) (hp : HarmonicPair x) :
    Lift (diagonal ℤ) x := by
  let u := (det x.a x.c * x.d.2, -(det x.a x.c * x.d.1))
  let v := (det x.a x.d * x.c.2, -(det x.a x.d * x.c.1))
  have maps (y : K × K) :
      act u v y = (det x.a x.c * det y x.d, det x.a x.d * det y x.c) := by
    simp only [act, u, v, det]
    apply Prod.ext <;> simp only <;> ring
  obtain ⟨_,hac,had,_,hbd,hcd⟩ := h
  have hdc : det x.d x.c ≠ 0 := by rw [det_flip]; exact neg_ne_zero.mpr hcd
  refine ⟨u, v, det x.a x.c * det x.a x.d, det x.a x.c * det x.b x.d,
    det x.a x.c * det x.c x.d, det x.a x.d * det x.d x.c, ?_,
    mul_ne_zero hac had, mul_ne_zero hac hbd, mul_ne_zero hac hcd, mul_ne_zero had hdc,
    ?_, ?_, ?_, ?_⟩
  · have eq : det u v = det x.a x.c * det x.a x.d * det x.d x.c := by
      simp only [det, u, v]
      ring
    rw [eq]
    exact mul_ne_zero (mul_ne_zero hac had) hdc
  · rw [maps]
    simp [diagonal, mul_comm]
  · rw [maps]
    simp only [diagonal, Int.cast_one, Int.cast_neg, mul_one, mul_neg, Prod.mk.injEq,
      true_and]
    unfold HarmonicPair at hp
    linear_combination hp
  · rw [maps]
    simp [diagonal, det, mul_comm]
  · rw [maps]
    simp [diagonal, det, mul_comm]

theorem lifted_alternative {x : Quad K} {z : Quad ℤ} (h : Distinct x)
    (hz : Lift z x) (q : ℤ) :
    (gram q z = 35*q^2 ∧ HarmonicPair x) ∨ 38*q^2 ≤ gram q z := by
  rcases gram_alternative (hz.distinct h) q with ⟨he,hp⟩ | he
  · exact Or.inl ⟨he, hz.harmonic hp⟩
  · exact Or.inr he

theorem gram_lower {x : Quad K} {z : Quad ℤ} (h : Distinct x)
    (hz : Lift z x) (q : ℤ) : 35*q^2 ≤ gram q z := by
  rcases lifted_alternative h hz q with ⟨he,_⟩ | he
  · exact he.ge
  · linarith [sq_nonneg q]

/-- Exact condition for a rank-two lift to beat the rank-one threshold. -/
theorem beats_rank_one {x : Quad K} (h : Distinct x) {q : ℤ} (hq : 0 < q) :
    (∃ z, Lift z x ∧ gram q z < (6*q)^2) ↔ HarmonicPair x := by
  constructor
  · rintro ⟨z,hz,hg⟩
    rcases lifted_alternative h hz q with ⟨_,hp⟩ | he
    · exact hp
    · linarith [sq_nonneg q]
  · intro hp
    refine ⟨diagonal ℤ, diagonal_lift h hp, ?_⟩
    rw [gram_diagonal]
    nlinarith

/-- Two lifts over the same four lines must pay at least 38q² on
one side, even when their independent matrix and scale choices differ. -/
theorem joint_obstruction (h3 : (3 : K) ≠ 0) {x : Quad K} (h : Distinct x)
    {z w : Quad ℤ} (hz : Lift z x) (hw : Lift w x.swap) (q : ℤ) :
    35*q^2 ≤ gram q z ∧ 35*q^2 ≤ gram q w ∧
    (38*q^2 ≤ gram q z ∨ 38*q^2 ≤ gram q w) := by
  refine ⟨gram_lower h hz q, gram_lower h.swap hw q, ?_⟩
  rcases lifted_alternative h hz q with ⟨_,hl⟩ | hl
  · rcases lifted_alternative h.swap hw q with ⟨_,hr⟩ | hr
    · exact (incompatible h3 h hl hr).elim
    · exact Or.inr hr
  · exact Or.inl hl


/-- A rank-one row evaluated on the four classes. The functional is
given by the determinant with t and each nonzero scale is independent. -/
def RankOne (x : Quad K) (z : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∃ (t : K × K) (a b c d : K), t ≠ (0,0) ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
    det t x.a = a * z.1 ∧ det t x.b = b * z.2.1 ∧
    det t x.c = c * z.2.2.1 ∧ det t x.d = d * z.2.2.2

/-- Squared norm when a class representative is repeated in its class. -/
def energy (q : ℤ) (z : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  q * (z.1^2 + 2*z.2.1^2 + 3*z.2.2.1^2 + 3*z.2.2.2^2)

theorem one_witness {x : Quad K} (h : Distinct x) : RankOne x (1,1,0,1) := by
  refine ⟨x.c, det x.c x.a, det x.c x.b, 1, det x.c x.d, ?_, ?_, ?_, one_ne_zero,
    h.2.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · intro hc
    exact h.2.1 (by rw [hc]; simp [det])
  · rw [det_flip]; exact neg_ne_zero.mpr h.2.1
  · rw [det_flip]; exact neg_ne_zero.mpr h.2.2.2.1
  all_goals simp [det, mul_comm]

private theorem at_most_one_zero {t x y : K × K} {a b : K} {i j : ℤ}
    (ht : t ≠ (0,0)) (h : det x y ≠ 0)
    (hi : det t x = a * i) (hj : det t y = b * j) : i ≠ 0 ∨ j ≠ 0 := by
  by_contra! hz
  rw [hz.1, Int.cast_zero, mul_zero] at hi
  rw [hz.2, Int.cast_zero, mul_zero] at hj
  apply ht
  apply Prod.ext
  · apply (mul_eq_zero.mp (show t.1 * det x y = 0 by
      unfold det at *
      linear_combination x.1*hj - y.1*hi)).resolve_right h
  · apply (mul_eq_zero.mp (show t.2 * det x y = 0 by
      unfold det at *
      linear_combination x.2*hj - y.2*hi)).resolve_right h

theorem energy_lower {x : Quad K} (h : Distinct x)
    {z : ℤ × ℤ × ℤ × ℤ} (hz : RankOne x z) {q : ℤ} (hq : 0 < q) :
    6*q ≤ energy q z := by
  obtain ⟨t,a,b,c,d,ht,_,_,_,_,ha,hb,hc,hd⟩ := hz
  obtain ⟨dab,dac,dad,dbc,dbd,dcd⟩ := h
  have sq1 {i : ℤ} (hi : i ≠ 0) : 1 ≤ i^2 := by
    have := sq_jump hi
    omega
  have ab := (at_most_one_zero ht dab ha hb).imp sq1 sq1
  have ac := (at_most_one_zero ht dac ha hc).imp sq1 sq1
  have ad := (at_most_one_zero ht dad ha hd).imp sq1 sq1
  have bc := (at_most_one_zero ht dbc hb hc).imp sq1 sq1
  have bd := (at_most_one_zero ht dbd hb hd).imp sq1 sq1
  have cd := (at_most_one_zero ht dcd hc hd).imp sq1 sq1
  have sa := sq_nonneg z.1
  have sb := sq_nonneg z.2.1
  have sc := sq_nonneg z.2.2.1
  have sd := sq_nonneg z.2.2.2
  rw [mul_comm 6]
  exact mul_le_mul_of_nonneg_left (by omega) hq.le

/-- Fourth powers of normalized volumes of the two kinds of weighted
representative in §9. Repetitions and higher ranks are treated separately. -/
def Score (q : ℤ) (x : Quad K) (m : ℤ) : Prop :=
  (∃ z, RankOne x z ∧ energy q z ^ 2 = m) ∨ (∃ z, Lift z x ∧ gram q z = m)

theorem score_lower {q m : ℤ} (hq : 0 < q) {x : Quad K} (h : Distinct x)
    (hm : Score q x m) : 35*q^2 ≤ m ∧ (HarmonicPair x ∨ 36*q^2 ≤ m) := by
  rcases hm with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
  · have hb := energy_lower h hz hq
    have hs : 36*q^2 ≤ energy q z ^ 2 := by nlinarith
    exact ⟨by linarith [sq_nonneg q], Or.inr hs⟩
  · refine ⟨gram_lower h hz q, ?_⟩
    rcases lifted_alternative h hz q with ⟨_,hp⟩ | he
    · exact Or.inl hp
    · exact Or.inr (by linarith [sq_nonneg q])

theorem score_one {x : Quad K} (h : Distinct x) (q : ℤ) :
    Score q x (36*q^2) := by
  left
  refine ⟨_, one_witness h, ?_⟩
  simp only [energy]
  ring

theorem score_harmonic {x : Quad K} (h : Distinct x) (hp : HarmonicPair x) (q : ℤ) :
    Score q x (35*q^2) :=
  Or.inr ⟨_, diagonal_lift h hp, gram_diagonal q⟩

theorem score_minimum {q : ℤ} (hq : 0 < q) {x : Quad K} (h : Distinct x) :
    (HarmonicPair x ∧ IsLeast {m | Score q x m} (35*q^2)) ∨
    (¬HarmonicPair x ∧ IsLeast {m | Score q x m} (36*q^2)) := by
  by_cases hp : HarmonicPair x
  · exact Or.inl ⟨hp, score_harmonic h hp q, fun _ hm => (score_lower hq h hm).1⟩
  · exact Or.inr ⟨hp, score_one h q, fun _ hm => (score_lower hq h hm).2.resolve_left hp⟩


/-- Fourth powers of joint products for a fixed choice of multiplicity.
Both sides must use the same projective configuration, with different
label orders for the weights. -/
def jointProducts (F : Type) [Field F] (q : ℤ) : Set ℤ :=
  {s | ∃ (x : Quad F) (a b : ℤ), Distinct x ∧ Score q x a ∧ Score q x.swap b ∧ s = a*b}

/-- Fourth powers when the two sides can choose their configurations independently. -/
def separateProducts (F : Type) [Field F] (q : ℤ) : Set ℤ :=
  {s | ∃ (x y : Quad F) (a b : ℤ), Distinct x ∧ Distinct y ∧
    Score q x a ∧ Score q y.swap b ∧ s = a*b}

theorem separate_lower {q a b : ℤ} (ha : 35*q^2 ≤ a) (hb : 35*q^2 ≤ b) :
    1225*q^4 ≤ a*b := by
  have hp : 0 ≤ 35*q^2 := by linarith [sq_nonneg q]
  calc
    _ = (35*q^2) * (35*q^2) := by ring
    _ ≤ _ := mul_le_mul ha hb hp (hp.trans ha)

/-- This comparison only needs the lower estimates and their equality
conditions. It applies also to candidates beyond the weighted model. -/
theorem joint_lower (h3 : (3 : K) ≠ 0) {x : Quad K} (h : Distinct x)
    {q a b : ℤ} (ha : 35*q^2 ≤ a ∧ (HarmonicPair x ∨ 36*q^2 ≤ a))
    (hb : 35*q^2 ≤ b ∧ (HarmonicPair x.swap ∨ 36*q^2 ≤ b)) :
    1260*q^4 ≤ a*b := by
  have hp : 0 ≤ 35*q^2 := by linarith [sq_nonneg q]
  rcases ha.2 with hl | hl
  · have hr := hb.2.resolve_left (incompatible h3 h hl)
    calc
      _ = (35*q^2) * (36*q^2) := by ring
      _ ≤ _ := mul_le_mul ha.1 hr (by linarith [sq_nonneg q]) (hp.trans ha.1)
  · calc
      _ = (36*q^2) * (35*q^2) := by ring
      _ ≤ _ := mul_le_mul hl hb.1 hp (hp.trans ha.1)

theorem joint_minimum (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {q : ℤ} (hq : 0 < q) :
    IsLeast (jointProducts K q) (1260*q^4) := by
  have h := distinct_diagonal h2
  constructor
  · refine ⟨_,_,_,h,score_harmonic h harmonic_diagonal q,score_one h.swap q,?_⟩
    ring
  · rintro _ ⟨x,a,b,hx,ha,hb,rfl⟩
    exact joint_lower h3 hx (score_lower hq hx ha) (score_lower hq hx.swap hb)

theorem separate_minimum (h2 : (2 : K) ≠ 0) {q : ℤ} (hq : 0 < q) :
    IsLeast (separateProducts K q) (1225*q^4) := by
  have h := distinct_diagonal h2
  have ha := score_harmonic h harmonic_diagonal q
  constructor
  · refine ⟨diagonal K,(diagonal K).swap,_,_,h,h.swap,ha,ha,?_⟩
    ring
  · rintro _ ⟨x,y,a,b,hx,hy,ha,hb,rfl⟩
    exact separate_lower (score_lower hq hx ha).1 (score_lower hq hy.swap hb).1

/-- The diagonal example and its relabeling exhibit the two ordered
pairs of optima used for the disjoint price intervals. -/
theorem endpoints (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {q : ℤ} (hq : 0 < q) :
    Distinct (diagonal K) ∧ Distinct (diagonal K).swap ∧
    IsLeast {m | Score q (diagonal K) m} (35*q^2) ∧
    IsLeast {m | Score q (diagonal K).swap m} (36*q^2) := by
  have h := distinct_diagonal h2
  refine ⟨h,h.swap,⟨score_harmonic h harmonic_diagonal q, fun _ hm => (score_lower hq h hm).1⟩,
    score_one h.swap q,?_⟩
  intro m hm
  exact (score_lower hq h.swap hm).2.resolve_left (incompatible h3 h harmonic_diagonal)

end Field

local instance : Fact (Nat.Prime 83) := ⟨by decide⟩

/-- The two strict tests give opposite answers in the representative
optimization. This includes the prime and size conditions of §8. -/
theorem obstruction_83 :
    Nat.Prime 83 ∧ 24 * 14 ≤ 83^2 ∧
    IsLeast (separateProducts (ZMod 83) 14) (1225 * 14^4) ∧
    IsLeast (jointProducts (ZMod 83) 14) (1260 * 14^4) ∧
    (1225 * 14^4 : ℤ) < 83^4 ∧ (83 : ℤ)^4 < 1260 * 14^4 := by
  have hp : Nat.Prime 83 := by decide
  have h2 : (2 : ZMod 83) ≠ 0 := by decide
  have h3 : (3 : ZMod 83) ≠ 0 := by decide
  exact ⟨hp, by decide, separate_minimum (q := 14) h2 (by decide),
    joint_minimum (q := 14) h2 h3 (by decide),
    by decide, by decide⟩

end ForcedLatticeStages.Harmonic
