import ForcedLatticeStages.Coordinates
import ForcedLatticeStages.Cyclic
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Order.Bounds.Basic

/-!
# Worst gaps over records, with attainable extrema

No finiteness of the type of presentations is presumed. We prove that the
images of retained records are finite whenever the fiber is finite. The
latter condition was proved for arbitrary finite coordinate frames.
-/

namespace ForcedLatticeStages
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {t : Table X Y}
  {l : Side X} {r : Side Y}

theorem SameRecord.self (p : Probes X) (l : Side X) : SameRecord p l l :=
  ⟨AddEquiv.refl _, fun _ _ => rfl⟩

/-- All possible metric inputs at a left record. -/
def leftChoices (t : Table X Y) (l : Side X) : Set (AddSubgroup X) :=
  {K | ∃ l', LeftValid t l' ∧ SameRecord t.lhs l l' ∧ l'.val.ker = K}

def rightChoices (t : Table X Y) (r : Side Y) : Set (AddSubgroup Y) :=
  {P | ∃ r', RightValid t r' ∧ SameRecord t.rhs r r' ∧ r'.projectedKernel = P}

theorem rectangle (h : Matches t l r) {K P} (hk : K ∈ leftChoices t l)
    (hp : P ∈ rightChoices t r) :
    ∃ M, Fits t M ∧ sectionAt M = K ∧ projected M = P := by
  obtain ⟨l', hl, he, rfl⟩ := hk
  obtain ⟨r', hr, hf, rfl⟩ := hp
  exact realize_match hl hr (transport_match h he hf)

section Scores
variable {D : Type*} [LinearOrder D] (a : AddSubgroup X → D) (b : AddSubgroup Y → D)

/-- An edge with the largest left score and smallest right score on its records. -/
def ExtremeEdge (t : Table X Y) (α β : D) : Prop :=
  ∃ l r, LeftValid t l ∧ RightValid t r ∧ Matches t l r ∧
    IsGreatest (a '' leftChoices t l) α ∧ IsLeast (b '' rightChoices t r) β

theorem extreme_realized {α β} (h : ExtremeEdge a b t α β) :
    ∃ M, Fits t M ∧ a (sectionAt M) = α ∧ b (projected M) = β := by
  obtain ⟨_, _, _, _, h, ⟨⟨_, hk, rfl⟩, _⟩, ⟨⟨_, hp, rfl⟩, _⟩⟩ := h
  obtain ⟨M, ok, hK, hP⟩ := rectangle h hk hp
  exact ⟨M, ok, congrArg a hK, congrArg b hP⟩

theorem edge_extrema (fin : Set.Finite {M | Fits t M})
    (hl : LeftValid t l) (hr : RightValid t r) (h : Matches t l r) :
    ∃ α β, ExtremeEdge a b t α β ∧ a l.val.ker ≤ α ∧ β ≤ b r.projectedKernel := by
  have H : l.val.ker ∈ leftChoices t l := ⟨l, hl, .self _ l, rfl⟩
  have J : r.projectedKernel ∈ rightChoices t r := ⟨r, hr, .self _ r, rfl⟩
  have fl : (leftChoices t l).Finite := by
    apply (fin.image sectionAt).subset
    intro K hK
    obtain ⟨M, ok, eq, _⟩ := rectangle h hK J
    exact ⟨M, ok, eq⟩
  have fr : (rightChoices t r).Finite := by
    apply (fin.image projected).subset
    intro P hP
    obtain ⟨M, ok, _, eq⟩ := rectangle h H hP
    exact ⟨M, ok, eq⟩
  obtain ⟨K, hk, ha⟩ := Set.exists_max_image _ a fl ⟨_, H⟩
  obtain ⟨P, hp, hb⟩ := Set.exists_min_image _ b fr ⟨_, J⟩
  refine ⟨a K, b P, ⟨l, r, hl, hr, h, ⟨⟨_, hk, rfl⟩, ?_⟩, ⟨⟨_, hp, rfl⟩, ?_⟩⟩,
    ha _ H, hb _ J⟩
  · rintro _ ⟨_, hm, rfl⟩
    exact ha _ hm
  · rintro _ ⟨_, hm, rfl⟩
    exact hb _ hm

theorem dominates (fin : Set.Finite {M | Fits t M}) {M} (ok : Fits t M) :
    ∃ α β, ExtremeEdge a b t α β ∧ a (sectionAt M) ≤ α ∧ β ≤ b (projected M) := by
  obtain ⟨_, _, hl, hr, h, hk, hp⟩ := (compatible_iff t _ _).mp ⟨M, ok, rfl, rfl⟩
  rw [← hk, ← hp]
  exact edge_extrema a b fin hl hr h

theorem strict_iff_edges (fin : Set.Finite {M | Fits t M}) :
    (∀ M, Fits t M → a (sectionAt M) < b (projected M)) ↔
      ∀ α β, ExtremeEdge a b t α β → α < β := by
  constructor
  · intro all α β h
    obtain ⟨M, ok, rfl, rfl⟩ := extreme_realized a b h
    exact all M ok
  · intro check M ok
    obtain ⟨α, β, e, ha, hb⟩ := dominates a b fin ok
    exact ha.trans_lt ((check α β e).trans_le hb)

theorem cyclic_splice (cyc : ∀ M, Fits t M → IsAddCyclic (FromLattice.common M))
    {M N} (hm : Fits t M) (hn : Fits t N) :
    ∃ P, Fits t P ∧ sectionAt P = sectionAt M ∧ projected P = projected N := by
  have := hm.finite
  have := hn.finite
  have hl := FromLattice.valid_left M hm
  have hr := FromLattice.valid_right N hn
  exact (compatible_iff _ _ _).mpr ⟨_, _, hl, hr,
    cyclic_matches hl hr (cyc M hm) (cyc N hn) ⟨M, hm, cyc M hm⟩,
    FromLattice.section_ker M, FromLattice.proj_ker N⟩

theorem cyclic_independence (cyc : ∀ M, Fits t M → IsAddCyclic (FromLattice.common M)) :
    (∀ M, Fits t M → a (sectionAt M) < b (projected M)) ↔
      ∀ M N, Fits t M → Fits t N → a (sectionAt M) < b (projected N) := by
  refine ⟨?_, fun all M h => all M M h h⟩
  intro all M N hm hn
  obtain ⟨P, hp, h1, h2⟩ := cyclic_splice cyc hm hn
  rw [← h1, ← h2]
  exact all P hp

theorem squarefree_independence (sq : Squarefree t.commonOrder) :
    (∀ M, Fits t M → a (sectionAt M) < b (projected M)) ↔
      ∀ M N, Fits t M → Fits t N → a (sectionAt M) < b (projected N) := by
  apply cyclic_independence
  intro M hm
  have := hm.finite
  exact cyclic_of_squarefree (hm.common_order.symm ▸ sq)
end Scores

section Gaps
variable {D : Type*} [AddCommGroup D] [LinearOrder D] [IsOrderedAddMonoid D]
  (a : AddSubgroup X → D) (b : AddSubgroup Y → D)

def gaps (t : Table X Y) : Set D :=
  {g | ∃ M, Fits t M ∧ b (projected M) - a (sectionAt M) = g}

def edgeGaps (t : Table X Y) : Set D :=
  {g | ∃ α β, ExtremeEdge a b t α β ∧ β - α = g}

/-- Exact minimum of edge gaps in Theorem 1, including numerical attainment. -/
theorem minimum_gap (fin : Set.Finite {M | Fits t M}) (ex : ∃ M, Fits t M) :
    ∃ g, IsLeast (gaps a b t) g ∧ IsLeast (edgeGaps a b t) g := by
  obtain ⟨M, hm, hmin⟩ := Set.exists_min_image _ (fun N => b (projected N) - a (sectionAt N))
    fin ex
  obtain ⟨α, β, he, ha, hb⟩ := dominates a b fin hm
  have least : ∀ N, Fits t N → β - α ≤ b (projected N) - a (sectionAt N) :=
    fun N ok => (sub_le_sub hb ha).trans (hmin N ok)
  obtain ⟨P, hp, rfl, rfl⟩ := extreme_realized a b he
  refine ⟨_, ⟨⟨P, hp, rfl⟩, ?_⟩, ⟨⟨_, _, he, rfl⟩, ?_⟩⟩
  · rintro _ ⟨N, hn, rfl⟩
    exact least N hn
  · rintro _ ⟨_, _, h, rfl⟩
    obtain ⟨N, hn, rfl, rfl⟩ := extreme_realized a b h
    exact least N hn

/-- Equality of the two numerical gaps requires *simultaneous* attainment. -/
theorem equality_iff {α β g : D} (hα : IsGreatest {v | ∃ M, Fits t M ∧ a (sectionAt M) = v} α)
    (hβ : IsLeast {v | ∃ M, Fits t M ∧ b (projected M) = v} β)
    (hg : IsLeast (gaps a b t) g) :
    g = β - α ↔ ∃ M, Fits t M ∧ a (sectionAt M) = α ∧ b (projected M) = β := by
  constructor
  · intro eq
    obtain ⟨M, ok, hgM⟩ := hg.1
    have low := hβ.2 (show b (projected M) ∈ _ from ⟨M, ok, rfl⟩)
    have high := hα.2 (show a (sectionAt M) ∈ _ from ⟨M, ok, rfl⟩)
    refine ⟨M, ok, high.antisymm ?_, le_antisymm ?_ low⟩
    · by_contra! h
      exact ((sub_lt_sub_left h β).trans_le (sub_le_sub_right low _)).ne ((hgM.trans eq).symm)
    · by_contra! h
      exact ((sub_lt_sub_right h α).trans_le (sub_le_sub_left high _)).ne ((hgM.trans eq).symm)
  · rintro ⟨M, ok, rfl, rfl⟩
    apply le_antisymm (hg.2 ⟨M, ok, rfl⟩)
    obtain ⟨N, hn, rfl⟩ := hg.1
    exact sub_le_sub (hβ.2 ⟨N, hn, rfl⟩) (hα.2 ⟨N, hn, rfl⟩)

end Gaps
end ForcedLatticeStages
