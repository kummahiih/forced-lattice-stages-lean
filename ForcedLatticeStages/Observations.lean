import ForcedLatticeStages.Gluing

/-!
# Labeled observations on a cut

The ambient groups X and Y may be infinite. For the paper take X = ℤ^S
and Y = ℤ^T. A probe A is the subgroup supported on a chosen set of axes.
The observation on A × B is the index of the section in A × B, computed
by Mathlib's relative index. This file constructs the side data directly
from any finite-index sublattice and proves the observation equations.
-/

namespace ForcedLatticeStages
open Gluing

variable {X Y G : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup G]

/-- A labeled collection of probes, including the empty and full probes. -/
structure Probes (X : Type) [AddCommGroup X] where
  use : AddSubgroup X → Prop
  empty : use ⊥
  full : use ⊤

/-- A labeled table of section indices. Entries outside the probes are immaterial. -/
structure Table (X Y : Type) [AddCommGroup X] [AddCommGroup Y] where
  lhs : Probes X
  rhs : Probes Y
  n : AddSubgroup X → AddSubgroup Y → ℕ

abbrev sectionAt (M : AddSubgroup (X × Y)) := M.comap (AddMonoidHom.inl X Y)
abbrev projected (M : AddSubgroup (X × Y)) := M.map (AddMonoidHom.snd X Y)

structure Fits (t : Table X Y) (M : AddSubgroup (X × Y)) : Prop where
  finite : Finite ((X × Y) ⧸ M)
  reads : ∀ A B, t.lhs.use A → t.rhs.use B → M.relIndex (A.prod B) = t.n A B

/-- A local realization. Only the image of val matters, so the finite group
may contain unused elements. The whole marked subgroup must be accessible. -/
structure Side (X : Type) [AddCommGroup X] where
  grp : Type
  [add : AddCommGroup grp]
  [fin : Finite grp]
  val : X →+ grp
  mark : AddSubgroup grp
  accessible : mark ≤ val.range

attribute [instance] Side.add Side.fin

namespace Side

def trace (l : Side X) (A : AddSubgroup X) : AddSubgroup l.mark :=
  (A.map l.val).comap l.mark.subtype

noncomputable def order (l : Side X) (A : AddSubgroup X) := Nat.card (A.map l.val)

theorem trace_top (l : Side X) : l.trace ⊤ = ⊤ := by
  apply top_unique
  intro z _
  change l.mark.subtype z ∈ AddSubgroup.map l.val ⊤
  rw [← AddMonoidHom.range_eq_map]
  exact l.accessible z.property

def projectedKernel (r : Side Y) : AddSubgroup Y := r.mark.comap r.val

end Side

/-- Use a single additive equivalence for all mixed observations.
Writing the equation multiplicatively avoids division in ℕ. -/
def Matches (t : Table X Y) (l : Side X) (r : Side Y) : Prop :=
  ∃ e : l.mark ≃+ r.mark, ∀ A B, t.lhs.use A → t.rhs.use B →
    t.n A B * Nat.card ↥(l.trace A ⊓ (r.trace B).comap e.toAddMonoidHom) =
      t.n A ⊥ * t.n ⊥ B

def LeftValid (t : Table X Y) (l : Side X) : Prop :=
  ∀ A, t.lhs.use A → l.order A = t.n A ⊥ ∧
    t.n A ⊤ * Nat.card (l.trace A) = t.n A ⊥ * t.n ⊥ ⊤

def RightValid (t : Table X Y) (r : Side Y) : Prop :=
  ∀ B, t.rhs.use B → r.order B = t.n ⊥ B ∧
    t.n ⊤ B * Nat.card (r.trace B) = t.n ⊤ ⊥ * t.n ⊥ B

theorem image_prod (a : X →+ G) (b : Y →+ G) (A : AddSubgroup X) (B : AddSubgroup Y) :
    (A.prod B).map (a.coprod b) = A.map a ⊔ B.map b := by
  ext z
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨⟨x, y⟩, h, rfl⟩
    exact ⟨a x, ⟨x, h.1, rfl⟩, b y, ⟨y, h.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

namespace FromLattice

variable (M : AddSubgroup (X × Y))

abbrev a := (QuotientAddGroup.mk' M).comp (AddMonoidHom.inl X Y)
abbrev b := (QuotientAddGroup.mk' M).comp (AddMonoidHom.inr X Y)
abbrev common := (a M).range ⊓ (b M).range

theorem kernel : ((a M).coprod (b M)).ker = M := by
  have he : (a M).coprod (b M) = QuotientAddGroup.mk' M := by
    ext1 z
    rw [AddMonoidHom.coprod_apply]
    change QuotientAddGroup.mk' M (z.1, 0) + QuotientAddGroup.mk' M (0, z.2) = _
    rw [← map_add]
    simp
  rw [he, QuotientAddGroup.ker_mk']

theorem read (A : AddSubgroup X) (B : AddSubgroup Y) :
    M.relIndex (A.prod B) = Nat.card ↥(A.map (a M) ⊔ B.map (b M)) := by
  exact (congrArg (fun U : AddSubgroup (X × Y) => U.relIndex (A.prod B))
    (kernel M).symm).trans (by rw [AddSubgroup.relIndex_ker, image_prod])

theorem section_ker : (a M).ker = sectionAt M := by
  ext x
  change QuotientAddGroup.mk' M (x, 0) = 0 ↔ (x, 0) ∈ M
  exact QuotientAddGroup.eq_zero_iff _

theorem proj_ker : (common M).comap (b M) = projected M := by
  ext y
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.1
    refine ⟨(-x, y), ?_, rfl⟩
    rw [← kernel M]
    change a M (-x) + b M y = 0
    rw [map_neg, hx, neg_add_cancel]
  · rintro ⟨⟨x, z⟩, h, rfl⟩
    have hz : a M x + b M z = 0 := by
      exact show (x, z) ∈ ((a M).coprod (b M)).ker by rw [kernel]; exact h
    exact ⟨⟨-x, by rw [map_neg, eq_neg_of_add_eq_zero_left hz, neg_neg]; rfl⟩, ⟨z, rfl⟩⟩

variable [Finite ((X × Y) ⧸ M)]

def leftSide : Side X where
  grp := (X × Y) ⧸ M
  val := a M
  mark := common M
  accessible := inf_le_left

def rightSide : Side Y where
  grp := (X × Y) ⧸ M
  val := b M
  mark := common M
  accessible := inf_le_right

theorem trace_card (A : AddSubgroup X) (B : AddSubgroup Y) :
    Nat.card ↥((leftSide M).trace A ⊓ (rightSide M).trace B) =
      Nat.card ↥(A.map (a M) ⊓ B.map (b M)) := by
  have h : A.map (a M) ⊓ B.map (b M) ≤ common M :=
    inf_le_inf (A.map_le_range _) (B.map_le_range _)
  exact Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv

variable {t : Table X Y} (ok : Fits t M)
include ok

theorem left_order (A : AddSubgroup X) (ha : t.lhs.use A) :
    (leftSide M).order A = t.n A ⊥ := by
  rw [← ok.reads A ⊥ ha t.rhs.empty, read, AddSubgroup.map_bot, sup_bot_eq]
  rfl

theorem right_order (B : AddSubgroup Y) (hb : t.rhs.use B) :
    (rightSide M).order B = t.n ⊥ B := by
  rw [← ok.reads ⊥ B t.lhs.empty hb, read, AddSubgroup.map_bot, bot_sup_eq]
  rfl

theorem overlap_count (A : AddSubgroup X) (B : AddSubgroup Y)
    (ha : t.lhs.use A) (hb : t.rhs.use B) :
    t.n A B * Nat.card ↥((leftSide M).trace A ⊓ (rightSide M).trace B) =
      t.n A ⊥ * t.n ⊥ B := by
  rw [← ok.reads A B ha hb, read, trace_card, sum_card, ← left_order M ok A ha,
    ← right_order M ok B hb]
  rfl

theorem valid_left : LeftValid t (leftSide M) := by
  intro A ha
  exact ⟨left_order M ok A ha, by
    have h := overlap_count M ok A ⊤ ha t.rhs.full
    rw [Side.trace_top] at h
    change t.n A ⊤ * Nat.card ↥((leftSide M).trace A ⊓ ⊤) = _ at h
    rw [inf_top_eq] at h
    exact h⟩

theorem valid_right : RightValid t (rightSide M) := by
  intro B hb
  exact ⟨right_order M ok B hb, by
    have h := overlap_count M ok ⊤ B t.lhs.full hb
    rw [Side.trace_top] at h
    change t.n ⊤ B * Nat.card ↥(⊤ ⊓ (rightSide M).trace B) = _ at h
    rw [top_inf_eq] at h
    exact h⟩

theorem matches_self : Matches t (leftSide M) (rightSide M) :=
  ⟨AddEquiv.refl _, overlap_count M ok⟩

end FromLattice

end ForcedLatticeStages
