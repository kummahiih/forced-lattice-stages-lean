import ForcedLatticeStages.Extrema
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Price minimization and strict corners

The abstract inputs are a modular strictly increasing rank, a submodular
cost, and attained extremal secants. No order on incomparable elements
is supplied. The application in §1a uses log covolume on rational subspaces.
-/

namespace ForcedLatticeStages

structure Cost (A : Type*) [Lattice A] where
  rank : A → ℝ
  cost : A → ℝ
  mono : StrictMono rank
  modular : ∀ u v, rank (u ⊓ v) + rank (u ⊔ v) = rank u + rank v
  submod : ∀ u v, cost (u ⊓ v) + cost (u ⊔ v) ≤ cost u + cost v

namespace Cost
variable {A : Type*} [Lattice A] (c : Cost A) {u v : A} {p q a b : ℝ}

noncomputable def price (p : ℝ) (u : A) := c.cost u - p * c.rank u

def Wins (p : ℝ) (u : A) : Prop := ∀ v, v ≠ u → c.price p u < c.price p v

def Corner (u : A) : Prop := ∃ p, c.Wins p u

theorem uncross (p : ℝ) (u v : A) :
    c.price p (u ⊓ v) + c.price p (u ⊔ v) ≤ c.price p u + c.price p v := by
  unfold price
  linarith only [c.submod u v, congrArg (p * ·) (c.modular u v)]

theorem nested (hpq : p < q) (hu : ∀ w, c.price p u ≤ c.price p w)
    (hv : ∀ w, c.price q v ≤ c.price q w) : u ≤ v := by
  by_contra h
  have hr := c.mono (show v < u ⊔ v from lt_of_le_not_ge le_sup_right
    (fun h' => h (le_trans le_sup_left h')))
  have key := mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hr)
  have hp := hu (u ⊓ v)
  have hq := hv (u ⊔ v)
  have unc := c.uncross p u v
  unfold price at hp hq unc
  linarith only [hp, hq, unc, key]

theorem comparable :
    c.Wins p u ↔ (∀ w, w < u → c.price p u < c.price p w) ∧
                  (∀ w, u < w → c.price p u < c.price p w) := by
  refine ⟨fun h => ⟨fun w hw => h w hw.ne, fun w hw => h w hw.ne'⟩, ?_⟩
  rintro ⟨lo, hi⟩ v h
  by_cases hv : u ≤ v
  · exact hi v (lt_of_le_of_ne hv (Ne.symm h))
  have hl := lo (u ⊓ v) (lt_of_le_not_ge inf_le_left
    (fun h' => hv (le_trans h' inf_le_right)))
  have hh : c.price p u ≤ c.price p (u ⊔ v) := by
    rcases (le_sup_left : u ≤ u ⊔ v).eq_or_lt with he|hlt
    · exact le_of_eq (congrArg (c.price p) he)
    · exact (hi _ hlt).le
  linarith only [c.uncross p u v, hl, hh]

noncomputable def slope (u v : A) := (c.cost v - c.cost u) / (c.rank v - c.rank u)

def Endpoints (u : A) (a b : ℝ) : Prop :=
  IsGreatest {x | ∃ w, w < u ∧ c.slope w u = x} a ∧
  IsLeast {x | ∃ w, u < w ∧ c.slope u w = x} b

theorem interval (e : c.Endpoints u a b) : c.Wins p u ↔ a < p ∧ p < b := by
  have down (w) (h : w < u) : c.price p u < c.price p w ↔ c.slope w u < p := by
    rw [slope, div_lt_iff₀ (sub_pos.mpr (c.mono h))]
    unfold price
    constructor <;> intro H <;> linarith only [H]
  have up (w) (h : u < w) : c.price p u < c.price p w ↔ p < c.slope u w := by
    rw [slope, lt_div_iff₀ (sub_pos.mpr (c.mono h))]
    unfold price
    constructor <;> intro H <;> linarith only [H]
  rw [comparable]
  constructor
  · rintro ⟨lo, hi⟩
    obtain ⟨w, hw, rfl⟩ := e.1.1
    obtain ⟨z, hz, rfl⟩ := e.2.1
    exact ⟨(down w hw).mp (lo w hw), (up z hz).mp (hi z hz)⟩
  · rintro ⟨ha, hb⟩
    exact ⟨fun w hw => (down w hw).mpr ((e.1.2 ⟨w, hw, rfl⟩).trans_lt ha),
      fun w hw => (up w hw).mpr (hb.trans_le (e.2.2 ⟨w, hw, rfl⟩))⟩

theorem corner_iff (e : c.Endpoints u a b) : c.Corner u ↔ a < b := by
  simp only [Corner, c.interval e]
  exact ⟨fun ⟨_, h, h'⟩ => h.trans h', exists_between⟩

end Cost

variable {S T A : Type} [Finite S] [Finite T] [Lattice A]

variable (t : Table (S → ℤ) (T → ℤ)) (a : AddSubgroup (S → ℤ) → ℝ)
  (b : AddSubgroup (T → ℤ) → ℝ) (c : AddSubgroup ((S → ℤ) × (T → ℤ)) → Cost A) (k : A)
  (e : ∀ M, Fits t M → (c M).Endpoints k (a (sectionAt M)) (b (projected M)))

include e in
theorem corners_iff_edges :
    (∀ M, Fits t M → (c M).Corner k) ↔ ∀ α β, ExtremeEdge a b t α β → α < β := by
  rw [← strict_iff_edges a b (finite_fiber t)]
  exact forall_congr' fun M => forall_congr' fun hm => (c M).corner_iff (e M hm)

include e in
theorem common_price_iff (ex : ∃ M, Fits t M) :
    (∃ p, ∀ M, Fits t M → (c M).Wins p k) ↔
    ∀ M N, Fits t M → Fits t N → a (sectionAt M) < b (projected N) := by
  constructor
  · rintro ⟨p, hp⟩ M N hm hn
    exact (((c M).interval (e M hm)).mp (hp M hm)).1.trans
      (((c N).interval (e N hn)).mp (hp N hn)).2
  · intro sep
    obtain ⟨M, hm, ha⟩ := Set.exists_max_image _ (fun N => a (sectionAt N)) (finite_fiber t) ex
    obtain ⟨N, hn, hb⟩ := Set.exists_min_image _ (fun P => b (projected P)) (finite_fiber t) ex
    obtain ⟨p, h, h'⟩ := exists_between (sep M N hm hn)
    exact ⟨p, fun P ok => ((c P).interval (e P ok)).mpr
      ⟨(ha P ok).trans_lt h, h'.trans_le (hb P ok)⟩⟩

include e in
theorem common_price_of_squarefree (ex : ∃ M, Fits t M) (sq : Squarefree t.commonOrder) :
    (∀ M, Fits t M → (c M).Corner k) ↔ ∃ p, ∀ M, Fits t M → (c M).Wins p k := by
  rw [common_price_iff t a b c k e ex, ← squarefree_independence a b sq]
  exact forall_congr' fun M => forall_congr' fun hm => (c M).corner_iff (e M hm)

end ForcedLatticeStages
