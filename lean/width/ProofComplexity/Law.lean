module
public import ProofComplexity.Sampling
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace ProofComplexity
open Filter Topology
open scoped Classical
variable {n k : ℕ}

/-- Counting measure normalized on indexed samples. Used only for k ≤ n. -/
noncomputable def prob (E : Sample n k → Prop) : ℝ :=
  (Fintype.card {ω : Sample n k // E ω} : ℝ) / Fintype.card (Sample n k)

theorem prob_eq (E : Sample n k → Prop) [DecidablePred E] :
    prob E = (Fintype.card {ω : Sample n k // E ω} : ℝ) / Fintype.card (Sample n k) := by
  unfold prob
  congr 2
  congr 1; exact Subsingleton.elim _ _

theorem prob_nonneg (E : Sample n k → Prop) : 0 ≤ prob E := by
  unfold prob
  positivity

theorem prob_mono {E F : Sample n k → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := by
  unfold prob
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  exact Fintype.card_le_of_injective (fun x => (⟨x.val, h _ x.property⟩ : {ω // F ω}))
    (fun _ _ he => Subtype.ext (congrArg (fun y : {ω // F ω} => y.val) he))

theorem prob_union (E F : Sample n k → Prop) :
    prob (fun ω => E ω ∨ F ω) ≤ prob E + prob F := by
  unfold prob
  rw [← add_div, ← Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  let f : {ω // E ω} ⊕ {ω // F ω} → {ω // E ω ∨ F ω} :=
    Sum.elim (fun x => ⟨x.val, Or.inl x.property⟩) (fun x => ⟨x.val, Or.inr x.property⟩)
  have hs : Function.Surjective f := by
    rintro ⟨ω, h|h⟩
    · exact ⟨Sum.inl ⟨ω,h⟩, rfl⟩
    · exact ⟨Sum.inr ⟨ω,h⟩, rfl⟩
  convert (Fintype.card_le_of_surjective f hs).trans_eq Fintype.card_sum using 1
  congr 1; exact Subsingleton.elim _ _

theorem prob_compl (h : k ≤ n) (E : Sample n k → Prop) :
    prob (fun ω => ¬ E ω) = 1 - prob E := by
  have pos : 0 < Fintype.card (Sample n k) := by
    rw [card_sample]
    exact pow_pos (Nat.mul_pos (Nat.choose_pos h) (by positivity)) _
  have hsub : Fintype.card {ω // E ω} ≤ Fintype.card (Sample n k) :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  rw [@prob_eq n k (fun ω => ¬ E ω) (fun ω => instDecidableNot), prob_eq E,
    Fintype.card_subtype_compl E, Nat.cast_sub hsub, sub_div, div_self (by positivity)]

/-- Only the tail matters. Both comparison constants can depend on the sequence. -/
def LogWidth (k : ℕ → ℕ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n in atTop,
    0 < k n ∧ k n ≤ n ∧ a * Real.log n ≤ k n ∧ (k n : ℝ) ≤ b * Real.log n

def GrowingWidth (k : ℕ → ℕ) : Prop :=
  Tendsto k atTop atTop ∧ ∀ᶠ n in atTop, 10 * k n ≤ n

theorem GrowingWidth.eventually_valid {w : ℕ → ℕ} (hw : GrowingWidth w) :
    ∀ᶠ n in atTop, 0 < w n ∧ w n ≤ n := by
  filter_upwards [hw.1.eventually (eventually_gt_atTop 0), hw.2] with n hk hn
  exact ⟨hk, by omega⟩

end ProofComplexity
