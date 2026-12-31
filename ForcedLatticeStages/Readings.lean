import ForcedLatticeStages.Products
import ForcedLatticeStages.Dual

/-!
# Labeled excess readings and the general slope test

The observation is indexed by the omitted coordinates, so the full view
has label (⊥, ⊥). The probabilistic input is the affine block entropy law
of the hidden-coset model. The reconstruction step is deterministic.
-/

namespace ForcedLatticeStages
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {t w : Table X Y}

noncomputable def bits (n : ℕ) := Real.log n / Real.log 2

noncomputable def Table.excess (t : Table X Y) (A : AddSubgroup X) (B : AddSubgroup Y) :=
  bits (t.n ⊤ ⊤) - bits (t.n A B)

theorem block_information (e rate : ℝ) (s t : ℕ) :
    (e + s*rate) + (e + t*rate) - (e + ((s+t : ℕ) : ℝ)*rate) = e := by
  rw [Nat.cast_add]
  ring

theorem recover_bits (ex : ∃ M, Fits t M) (A : AddSubgroup X) (B : AddSubgroup Y) :
    t.excess ⊥ ⊥ - t.excess A B = bits (t.n A B) := by
  obtain ⟨M,ok⟩ := ex
  have one := ok.reads ⊥ ⊥ t.lhs.empty t.rhs.empty
  rw [FromLattice.read, AddSubgroup.map_bot, AddSubgroup.map_bot, sup_bot_eq,
    AddSubgroup.card_bot] at one
  simp [Table.excess, ← one, bits]

theorem same_readings (ht : ∃ M, Fits t M) (hw : ∃ M, Fits w M)
    (hl : t.lhs = w.lhs) (hr : t.rhs = w.rhs)
    (eq : ∀ A B, t.lhs.use A → t.rhs.use B → t.excess A B = w.excess A B) :
    ∀ M, Fits t M ↔ Fits w M := by
  have n : ∀ A B, t.lhs.use A → t.rhs.use B → t.n A B = w.n A B := by
    intro A B ha hb
    have e := recover_bits ht A B
    rw [eq ⊥ ⊥ t.lhs.empty t.rhs.empty, eq A B ha hb, recover_bits hw] at e
    have hp := ht.choose_spec.index_pos A B ha hb
    have hq := hw.choose_spec.index_pos A B (hl ▸ ha) (hr ▸ hb)
    have hlog := congrArg (· * Real.log 2) e.symm
    simp only [bits, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] at hlog
    have H := Real.log_injOn_pos (show (t.n A B : ℝ) ∈ Set.Ioi 0 from
      by rw [Set.mem_Ioi]; exact_mod_cast hp) (show (w.n A B : ℝ) ∈ Set.Ioi 0 from by rw [Set.mem_Ioi]; exact_mod_cast hq) hlog
    exact_mod_cast H
  intro M
  constructor
  · intro hm
    refine ⟨hm.finite, fun A B ha hb => ?_⟩
    rw [← hl] at ha
    rw [← hr] at hb
    exact (hm.reads A B ha hb).trans (n A B ha hb)
  · intro hm
    exact ⟨hm.finite, fun A B ha hb =>
      (hm.reads A B (hl ▸ ha) (hr ▸ hb)).trans (n A B ha hb).symm⟩

section Slopes
variable {S T : Type} [Fintype S] [Fintype T] {n : Table (S → ℤ) (T → ℤ)}
    {M : AddSubgroup ((S → ℤ) × (T → ℤ))}

omit [Fintype S] [Fintype T] in
/-- The full observed index is always an admissible common modulus. -/
theorem Fits.grid (hm : Fits n M) (x : S → ℤ) : n.n ⊤ ⊤ • x ∈ sectionAt M := by
  rw [← hm.full_index, sectionAt, AddSubgroup.mem_comap, map_nsmul]
  exact M.nsmul_index_mem _

omit [Fintype T] in
theorem Fits.scaledDual (hm : Fits n M) :
    (fun y : S → ℝ => (n.n ⊤ ⊤ : ℝ) • y) '' Dual.dual ℝ (sectionAt M) =
      Dual.embed ℝ '' Dual.grid (n.n ⊤ ⊤) (sectionAt M) :=
  Dual.dual_eq (hm.index_pos _ _ n.lhs.full n.rhs.full) hm.grid

theorem slope_edges (n : Table (S → ℤ) (T → ℤ)) :
    (∀ M, Fits n M → Metric.last (n.n ⊤ ⊤) (sectionAt M) < Metric.first (projected M)) ↔
      ∀ a b, ExtremeEdge (Metric.last (n.n ⊤ ⊤)) Metric.first n a b → a < b :=
  strict_iff_edges _ _ (finite_fiber n)

end Slopes
end ForcedLatticeStages
