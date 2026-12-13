module
public import ProofComplexity.Static

@[expose] public section
namespace ProofComplexity
open Finset
universe u
variable {σ : Type} [DecidableEq σ] {K : Type u} [Field K]
  {F : Set (Clause σ)} {U : Finset σ}

noncomputable def point (K : Type u) [Field K] (U t : Finset σ) : Cube σ K :=
  fun x => if x ∩ U = t ∩ U then 1 else 0

theorem point_insert (i : σ) (U t : Finset σ) :
    point K (insert i U) t = if i ∈ t then bit K i * point K U t
      else point K U t - bit K i * point K U t := by
  funext x
  have e : x ∩ insert i U = t ∩ insert i U ↔
      (i ∈ x ↔ i ∈ t) ∧ x ∩ U = t ∩ U := by
    simp only [Finset.ext_iff, mem_inter, mem_insert]
    grind
  simp only [point, e]
  by_cases h : i ∈ t <;> by_cases hx : i ∈ x <;> simp [point, bit, h, hx]

theorem point_W {c : Clause σ} (hc : c ∈ F) (hsub : c.vars ⊆ U)
    {t : Finset σ} (ht : t ∩ c.vars = c.neg) : point K U t ∈ W K F U.card := by
  suffices ∀ A : Finset σ, point K (A ∪ c.vars) t ∈ W K F (A.card+c.vars.card) by
    simpa only [sdiff_union_of_subset hsub, card_sdiff_add_card_eq_card hsub]
      using this (U \ c.vars)
  intro A
  induction A using Finset.induction_on with
  | empty =>
    have he : point K c.vars t = ml σ K (poly K c) := by
      funext x
      simp [point, ht, poly_apply]
    simp only [empty_union, he, card_empty, zero_add]
    simpa [mono] using W_row (K := K) (d := c.vars.card) (A := ∅) hc (by simp)
  | insert i A hi ih =>
    rw [insert_union, point_insert, card_insert_of_notMem hi, Nat.add_right_comm]
    split
    · exact W_bit i ih
    · exact (W K F (A.card+c.vars.card+1)).sub_mem (W_mono (Nat.le_succ _) ih) (W_bit i ih)

/-- Full support interpolation, with a degree cost equal to the local ambient size. -/
theorem full_W {f : Cube σ K} (dep : ∀ x, f (x ∩ U) = f x)
    (hit : ∀ t, f t ≠ 0 → ∃ c ∈ F, c.vars ⊆ U ∧ t ∩ c.vars = c.neg) :
    f ∈ W K F U.card := by
  classical
  have e : f = ∑ t ∈ U.powerset, f t • point K U t := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (x ∩ U)
      (mem_powerset.mpr inter_subset_right)]
    · simp [point, dep]
    · intro t ht hne
      simp [point, inter_eq_left.mpr (mem_powerset.mp ht), Ne.symm hne]
  rw [e]
  apply Submodule.sum_mem
  intro t _
  by_cases h : f t = 0
  · simp [h]
  obtain ⟨c, hc, hsub, ht⟩ := hit t h
  exact Submodule.smul_mem _ _ (point_W hc hsub ht)

end ProofComplexity
