import ForcedLatticeStages.Cyclic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The plane compatibility criterion (Proposition 3)

At common order p² only pairs of order-p traces can vary in their
intersection size. This part is independent of the exponent. If the two
marks are vector spaces over the prime field then the identification is
automatically linear. It induces a projectivity, and the complete mixed
test reduces to the prescribed incidences of one-dimensional subspaces.
-/

namespace ForcedLatticeStages.Plane

variable {p : ℕ} [Fact p.Prime]

section Orders
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

private theorem trichotomy (A : AddSubgroup G) (hg : Nat.card G = p ^ 2) :
    Nat.card A = 1 ∨ Nat.card A = p ∨ Nat.card A = Nat.card G := by
  have hd : Nat.card A ∣ p ^ 2 := hg ▸ A.card_addSubgroup_dvd_card
  obtain ⟨k,hk,ha⟩ := (Nat.dvd_prime_pow (Fact.out (p := p.Prime))).mp hd
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp [ha, hg]

variable [Finite G] [Finite H]

omit [Fact p.Prime] in
/-- Equality is precisely the nontrivial intersection case for two
subgroups of the same prime order. -/
theorem lines_eq_iff {A B : AddSubgroup G} (ha : Nat.card A = p) (hb : Nat.card B = p) :
    A = B ↔ Nat.card ↥(A ⊓ B) = p := by
  constructor
  · rintro rfl
    rw [inf_idem,ha]
  · intro hc
    exact (AddSubgroup.eq_of_le_of_card_ge inf_le_left (ha.trans hc.symm).le).symm.trans
      (AddSubgroup.eq_of_le_of_card_ge inf_le_right (hb.trans hc.symm).le)

omit [Finite H] in
private theorem compare_lines {A B : AddSubgroup G} {C D : AddSubgroup H}
    (ha : Nat.card A = p) (hb : Nat.card B = p) (hc : Nat.card C = p) :
    Nat.card ↥(A ⊓ B) = Nat.card ↥(C ⊓ D) ↔ (A = B ↔ Nat.card ↥(C ⊓ D) = p) := by
  rw [lines_eq_iff ha hb]
  constructor
  · intro h
    rw [h]
  · intro h
    have hp := Fact.out (p := p.Prime)
    have h₁ := (Nat.dvd_prime hp).mp
      ((AddSubgroup.card_dvd_of_le (inf_le_left : A ⊓ B ≤ A)).trans (dvd_of_eq ha))
    have h₂ := (Nat.dvd_prime hp).mp
      ((AddSubgroup.card_dvd_of_le (inf_le_left : C ⊓ D ≤ C)).trans (dvd_of_eq hc))
    rcases h₁ with e | e
    · exact e.trans (h₂.resolve_right (fun k => hp.ne_one ((h.mpr k).symm.trans e))).symm
    · exact e.trans (h.mp e).symm

/-- At order p² compare two arrangements having the same two trace orders.
In all cases other than a pair of lines the intersection size is forced. -/
theorem compare_intersections {A B : AddSubgroup G} {C D : AddSubgroup H}
    (hg : Nat.card G = p ^ 2) (hh : Nat.card H = p ^ 2)
    (ha : Nat.card A = Nat.card C) (hb : Nat.card B = Nat.card D) :
    Nat.card ↥(A ⊓ B) = Nat.card ↥(C ⊓ D) ↔
      (Nat.card A = p → Nat.card B = p → (A = B ↔ Nat.card ↥(C ⊓ D) = p)) := by
  by_cases e : Nat.card A = p
  · by_cases f : Nat.card B = p
    · simpa only [e,f,true_implies] using
        (compare_lines (D := D) e f (ha.symm.trans e))
    · simp only [f, false_implies, implies_true, iff_true]
      rcases trichotomy B hg with k | k | k
      · rw [B.eq_bot_of_card_eq k, D.eq_bot_of_card_eq (hb.symm.trans k), inf_bot_eq, inf_bot_eq,
          AddSubgroup.card_bot, AddSubgroup.card_bot]
      · exact (f k).elim
      · rw [B.eq_top_of_card_eq k,
          D.eq_top_of_card_eq (hb.symm.trans (k.trans (hg.trans hh.symm))), inf_top_eq, inf_top_eq,ha]
  · simp only [e, false_implies, iff_true]
    rcases trichotomy A hg with k | k | k
    · rw [A.eq_bot_of_card_eq k, C.eq_bot_of_card_eq (ha.symm.trans k), bot_inf_eq, bot_inf_eq,
        AddSubgroup.card_bot, AddSubgroup.card_bot]
    · exact (e k).elim
    · rw [A.eq_top_of_card_eq k,
        C.eq_top_of_card_eq (ha.symm.trans (k.trans (hg.trans hh.symm))), top_inf_eq, top_inf_eq,hb]

end Orders



variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {t : Table X Y}
  {l : Side X} {r : Side Y} {M : AddSubgroup (X × Y)}

open FromLattice

/-- The measured intersection count for any concrete realization. -/
theorem observed_count (ok : Fits t M)
    (A : AddSubgroup X) (B : AddSubgroup Y) (ha : t.lhs.use A) (hb : t.rhs.use B) :
    let _ := ok.finite
    Nat.card ↥((leftSide M).trace A ⊓ (rightSide M).trace B) = t.commonCount A B := by
  have := ok.finite
  rw [Table.commonCount, ← overlap_count M ok A B ha hb,
    Nat.mul_div_cancel_left _ (ok.index_pos _ _ ha hb)]

/-- The full mixed equation for a prescribed identification is equivalent
to comparing only the order-p incidences. -/
theorem mixed_iff (okl : LeftValid t l) (okr : RightValid t r)
    (ex : ∃ M, Fits t M) (ord : t.commonOrder = p ^ 2)
    (e : l.mark ≃+ r.mark)
    (A : AddSubgroup X) (B : AddSubgroup Y) (ha : t.lhs.use A) (hb : t.rhs.use B) :
    t.n A B * Nat.card ↥(l.trace A ⊓ (r.trace B).comap e.toAddMonoidHom) =
      t.n A ⊥ * t.n ⊥ B ↔
      (Nat.card (l.trace A) = p → Nat.card (r.trace B) = p →
        (l.trace A = (r.trace B).comap e.toAddMonoidHom ↔ t.commonCount A B = p)) := by
  obtain ⟨M,ok⟩ := ex
  have := ok.finite
  have hex : ∃ N, Fits t N := ⟨M,ok⟩
  have hl := (okl.mark_order hex).trans ord
  have hm : Nat.card (leftSide M).mark = p ^ 2 := ok.common_order.trans ord
  have ha' := (okl.trace_order hex A ha).trans ((valid_left M ok).trace_order hex A ha).symm
  have hb' : Nat.card ((r.trace B).comap e.toAddMonoidHom) = Nat.card (r.trace B) := by
    erw [AddSubgroup.comap_equiv_eq_map_symm e (r.trace B), AddSubgroup.card_map_of_injective e.symm.injective]
  have hb'' := hb'.trans ((okr.trace_order hex B hb).trans
    ((valid_right M ok).trace_order hex B hb).symm)
  rw [← overlap_count M ok A B ha hb, Nat.mul_right_inj (ok.index_pos _ _ ha hb).ne']
  have he := compare_intersections hl hm ha' hb''
  rw [hb', observed_count ok A B ha hb] at he
  rw [observed_count ok A B ha hb]
  exact he

section Field
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Module (ZMod p) G] [Module (ZMod p) H]

/-- Every additive subgroup of a prime-field vector space is a subspace. -/
def space (p : ℕ) {G : Type*} [AddCommGroup G] [Module (ZMod p) G] (A : AddSubgroup G) :
    Submodule (ZMod p) G where
  __ := A
  smul_mem' c z hz := by
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective c
    rw [Int.cast_smul_eq_zsmul]
    exact A.zsmul_mem hz k

theorem map_linear (e : G ≃+ H) (c : ZMod p) (z : G) : e (c • z) = c • e z := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective c
  rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]

theorem finrank_iff [Finite G] (d : ℕ) :
    Module.finrank (ZMod p) G = d ↔ Nat.card G = p ^ d := by
  have : Module.Finite (ZMod p) G := Module.Finite.of_finite
  have h := Nat.card_congr (Module.finBasis (ZMod p) G).equivFun.toEquiv
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod] at h
  rw [h, Nat.pow_right_inj (Fact.out (p := p.Prime)).one_lt]

theorem line_iff [Finite G] (A : AddSubgroup G) :
    Module.finrank (ZMod p) (space p A) = 1 ↔ Nat.card A = p := by
  rw [finrank_iff, pow_one]
  rfl

theorem map_iff (e : G ≃ₗ[ZMod p] H) (A : AddSubgroup G) (B : AddSubgroup H) :
    (space p A).map e.toLinearMap = space p B ↔ A = B.comap e.toAddEquiv.toAddMonoidHom := by
  constructor
  · intro he
    have hc := Submodule.comap_map_eq_of_injective (f := e.toLinearMap) e.injective (space p A)
    rw [he] at hc
    exact congrArg Submodule.toAddSubgroup hc.symm
  · intro he
    apply Submodule.ext
    intro w
    obtain ⟨z,rfl⟩ := e.surjective w
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨a,ha,hh⟩
      obtain rfl := e.injective hh
      exact show a ∈ B.comap e.toAddEquiv.toAddMonoidHom by rw [← he]; exact ha
    · intro hz
      exact ⟨z,show z ∈ A by rw [he]; exact hz,rfl⟩

end Field



/-- Which pairs of line probes are prescribed to coincide is observable. -/
def Link (p : ℕ) (t : Table X Y) (A : AddSubgroup X) (B : AddSubgroup Y) : Prop :=
  t.lhs.use A ∧ t.rhs.use B ∧ t.commonCount A ⊤ = p ∧
    t.commonCount ⊤ B = p ∧ t.commonCount A B = p

/-- This formulation also covers order p² marks without assuming a vector
space structure. -/
theorem matches_iff_orders (okl : LeftValid t l) (okr : RightValid t r)
    (ex : ∃ M, Fits t M) (ord : t.commonOrder = p ^ 2) :
    Matches t l r ↔
      ∃ e : l.mark ≃+ r.mark, ∀ A B, t.lhs.use A → t.rhs.use B →
        Nat.card (l.trace A) = p → Nat.card (r.trace B) = p →
        (l.trace A = (r.trace B).comap e.toAddMonoidHom ↔ Link p t A B) := by
  apply exists_congr
  intro e
  apply forall_congr'
  intro A
  apply forall_congr'
  intro B
  apply imp_congr_right
  intro ha
  apply imp_congr_right
  intro hb
  rw [mixed_iff okl okr ex ord e A B ha hb]
  apply forall_congr'
  intro hl
  apply forall_congr'
  intro hr
  have ha' := (okl.trace_order ex A ha).symm.trans hl
  have hb' := (okr.trace_order ex B hb).symm.trans hr
  simp only [Link, ha, hb, ha', hb', true_and]

omit [Fact p.Prime] in
/-- Every length-three zigzag of links closes to a rectangle. Equivalently,
the non-isolated components of the labeled link graph are complete bipartite.
Neither a chosen plane model nor any distinctness of the probe labels is required. -/
theorem rectangle_links (ex : ∃ M, Fits t M)
    {A A' : AddSubgroup X} {B B' : AddSubgroup Y}
    (h : Link p t A B) (h' : Link p t A' B) (k : Link p t A' B') : Link p t A B' := by
  obtain ⟨M,ok⟩ := ex
  have := ok.finite
  have hex : ∃ N, Fits t N := ⟨M,ok⟩
  have hl := valid_left M ok
  have hr := valid_right M ok
  have link {C D} (w : Link p t C D) : (leftSide M).trace C = (rightSide M).trace D := by
    apply (lines_eq_iff ((hl.trace_order hex C w.1).trans w.2.2.1)
      ((hr.trace_order hex D w.2.1).trans w.2.2.2.1)).mpr
    exact (observed_count ok C D w.1 w.2.1).trans w.2.2.2.2
  refine ⟨h.1,k.2.1,h.2.2.1,k.2.2.2.1,?_⟩
  rw [← observed_count ok A B' h.1 k.2.1]
  exact (lines_eq_iff ((hl.trace_order hex A h.1).trans h.2.2.1)
    ((hr.trace_order hex B' k.2.1).trans k.2.2.2.1)).mp
    ((link h).trans ((link h').symm.trans (link k)))

omit [Fact p.Prime] in
/-- Nested indices giving the same trace order yield the same trace. -/
theorem nested {A A' : AddSubgroup X} (le : A ≤ A')
    (order : Nat.card (l.trace A) = Nat.card (l.trace A')) :
    l.trace A = l.trace A' := by
  apply AddSubgroup.eq_of_le_of_card_ge _ order.symm.le
  exact AddSubgroup.comap_mono (AddSubgroup.map_mono le)

section Projective

variable [Module (ZMod p) l.mark] [Module (ZMod p) r.mark]

/-- Proposition 3, the exact projective compatibility criterion. An
invertible linear map has to match precisely the prescribed pairs of
lines, neither losing specified links nor adding unobserved ones. -/
theorem matches_iff_projectivity (okl : LeftValid t l) (okr : RightValid t r)
    (ex : ∃ M, Fits t M) (ord : t.commonOrder = p ^ 2) :
    Matches t l r ↔
      ∃ e : l.mark ≃ₗ[ZMod p] r.mark, ∀ A B, t.lhs.use A → t.rhs.use B →
        Module.finrank (ZMod p) (space p (l.trace A)) = 1 →
        Module.finrank (ZMod p) (space p (r.trace B)) = 1 →
        ((space p (l.trace A)).map e.toLinearMap = space p (r.trace B) ↔ Link p t A B) := by
  rw [matches_iff_orders okl okr ex ord]
  constructor
  · rintro ⟨e,he⟩
    refine ⟨e.toLinearEquiv (map_linear e), fun A B ha hb hl hr => ?_⟩
    rw [map_iff]
    exact he A B ha hb ((line_iff _).mp hl) ((line_iff _).mp hr)
  · rintro ⟨e,he⟩
    refine ⟨e.toAddEquiv, fun A B ha hb hl hr => ?_⟩
    rw [← map_iff e]
    exact he A B ha hb ((line_iff _).mpr hl) ((line_iff _).mpr hr)

end Projective



/-- The non-isolated labels specify a partial bijection of *distinct*
lines. The two sides can come from different realizations: each is
required only to have at least one partner of its own. -/
theorem linked_bijection (ex : ∃ M, Fits t M) (ord : t.commonOrder = p ^ 2)
    (okl : LeftValid t l) (okr : RightValid t r)
    (lext : ∃ r', RightValid t r' ∧ Matches t l r')
    (rext : ∃ l', LeftValid t l' ∧ Matches t l' r)
    {A A' : AddSubgroup X} {B B' : AddSubgroup Y}
    (h : Link p t A B) (k : Link p t A' B') :
    (l.trace A = l.trace A' ↔ Link p t A B') ∧
      (r.trace B = r.trace B' ↔ Link p t A B') := by
  obtain ⟨r',okr',hl⟩ := lext
  obtain ⟨l',okl',hr⟩ := rext
  obtain ⟨e,he⟩ := (matches_iff_orders okl okr' ex ord).mp hl
  obtain ⟨f,hf⟩ := (matches_iff_orders okl' okr ex ord).mp hr
  have ha := (okl.trace_order ex A h.1).trans h.2.2.1
  have hb := (okr.trace_order ex B' k.2.1).trans k.2.2.2.1
  have ha' := (okl'.trace_order ex A h.1).trans h.2.2.1
  have hb' := (okr'.trace_order ex B' k.2.1).trans k.2.2.2.1
  constructor
  · have hk := (he A' B' k.1 k.2.1
      ((okl.trace_order ex A' k.1).trans k.2.2.1) hb').mpr k
    rw [hk]
    exact he A B' h.1 k.2.1 ha hb'
  · have hh := (hf A B h.1 h.2.1 ha'
      ((okr.trace_order ex B h.2.1).trans h.2.2.2.1)).mpr h
    rw [← hf A B' h.1 k.2.1 ha' hb, hh]
    exact (AddSubgroup.comap_injective (f := f.toAddMonoidHom) f.surjective).eq_iff.symm


end ForcedLatticeStages.Plane
