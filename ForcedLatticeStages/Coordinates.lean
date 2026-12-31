import ForcedLatticeStages.Forcing
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Integral coordinate frames and finite fibers

The product (S → ℤ) × (T → ℤ) puts the ambient grid in cut order.
No enumeration of the fiber is needed. Reduction modulo the observed
full index is injective on the set of compatible subgroups.
-/

namespace ForcedLatticeStages

variable {S T : Type}

/-- Set all entries outside A to zero. -/
def axes (A : Set S) : AddSubgroup (S → ℤ) where
  carrier := {x | ∀ i, i ∉ A → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {x y} hx hy i hi := by simp [hx i hi, hy i hi]
  neg_mem' {x} hx i hi := by simp [hx i hi]

theorem axes_empty : axes (∅ : Set S) = ⊥ := by
  ext x
  change (∀ i, i ∉ (∅ : Set S) → x i = 0) ↔ x = 0
  simp [funext_iff]

theorem axes_full : axes (Set.univ : Set S) = ⊤ := by
  apply top_unique
  intro x _
  exact fun i hi => (hi (Set.mem_univ i)).elim

def coordinateProbes (S : Type) : Probes (S → ℤ) where
  use P := ∃ A, axes A = P
  empty := ⟨∅, axes_empty⟩
  full := ⟨Set.univ, axes_full⟩

theorem coordinate_readings {t : Table (S → ℤ) (T → ℤ)}
    (hS : t.lhs = coordinateProbes S) (hT : t.rhs = coordinateProbes T)
    (M : AddSubgroup ((S → ℤ) × (T → ℤ))) :
    Fits t M ↔ M.FiniteIndex ∧ ∀ A B, M.relIndex ((axes A).prod (axes B)) =
      t.n (axes A) (axes B) := by
  constructor
  · intro ok
    refine ⟨AddSubgroup.finiteIndex_iff_finite_quotient.mpr ok.finite, fun A B =>
      ok.reads _ _ ?_ ?_⟩
    · rw [hS]
      exact ⟨A, rfl⟩
    · rw [hT]
      exact ⟨B, rfl⟩
  · rintro ⟨fin, reads⟩
    refine ⟨AddSubgroup.finiteIndex_iff_finite_quotient.mp fin, ?_⟩
    rw [hS, hT]
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact reads A B

def reduce (S : Type) (n : ℕ) : (S → ℤ) →+ (S → ZMod n) where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem reduce_zero {x : S → ℤ} {n : ℕ} (h : reduce S n x = 0) :
    ∃ z, x = n • z := by
  have hd (i : S) : (n : ℤ) ∣ x i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
  choose z hz using hd
  refine ⟨z, ?_⟩
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul, hz]

theorem Fits.full_index {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {t : Table X Y}
    {M : AddSubgroup (X × Y)} (ok : Fits t M) : M.index = t.n ⊤ ⊤ := by
  have ht : (⊤ : AddSubgroup X).prod (⊤ : AddSubgroup Y) = ⊤ := by
    ext z
    simp
  rw [← ok.reads ⊤ ⊤ t.lhs.full t.rhs.full, ht, AddSubgroup.relIndex_top_right]

theorem finite_fiber [Finite S] [Finite T] (t : Table (S → ℤ) (T → ℤ)) :
    Set.Finite {M | Fits t M} := by
  by_cases ex : ∃ M, Fits t M
  · obtain ⟨M, ok⟩ := ex
    let d := t.n ⊤ ⊤
    have := ok.finite
    have : NeZero d := ⟨by unfold d; rw [← ok.full_index]; exact M.index_ne_zero_of_finite⟩
    let π := (reduce S d).prodMap (reduce T d)
    have key (N) (hn : Fits t N) : π.ker ≤ N := by
      rintro ⟨x, y⟩ h
      change (reduce S d x, reduce T d y) = (0, 0) at h
      obtain ⟨u, rfl⟩ := reduce_zero (congrArg Prod.fst h : reduce S d x = 0)
      obtain ⟨v, rfl⟩ := reduce_zero (congrArg Prod.snd h : reduce T d y = 0)
      have hh := N.nsmul_index_mem (u, v)
      rw [hn.full_index] at hh
      exact hh
    apply Set.finite_coe_iff.mp
    apply Finite.of_injective (fun N : {M // Fits t M} => ((N.val.map π).carrier))
    intro N P h
    exact Subtype.ext (AddSubgroup.map_injective_of_ker_le π
      (key N.val N.property) (key P.val P.property) (SetLike.coe_injective h))
  · exact (Set.finite_empty).subset fun _ h => (ex ⟨_, h⟩).elim

end ForcedLatticeStages
