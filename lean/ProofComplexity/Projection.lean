module
public import ProofComplexity.Heavy
public import ProofComplexity.Autarky

@[expose] public section
namespace ProofComplexity
open Finset
open scoped Classical
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {B C : Finset (Clause σ)} {T A Y : Finset σ}

/-- Clauses still at risk after assigning the active matched variables. -/
noncomputable def risk (B C : Finset (Clause σ)) (A : Finset σ) :=
  B.filter fun c => c ∉ C ∧ ¬ Disjoint c.vars A

/-- A is the nonfrozen part of the projection and Y the unlisted variables.
    Selected clauses touching A already have distinct satisfying coordinates in A minus Y. -/
theorem projected_heavy (lean : ¬ Removable B T) (avoid : Disjoint T A)
    (touch : ∃ c ∈ B, ¬ Disjoint c.vars A) (hy : Y ⊆ A)
    (fixed : ∃ t : Finset σ, ∀ c ∈ C, ¬ Disjoint c.vars A →
      ∃ i ∈ c.vars, i ∈ A \ Y ∧ ¬ (i ∈ t ↔ i ∈ c.neg))
    (wide : ∀ c ∈ risk B C A, 3 ≤ (c.vars ∩ Y).card) :
    ∃ v ∈ Y, 1/10 < ∑ c ∈ risk B C A with v ∈ c.vars, (3/4:ℝ)^(c.vars ∩ Y).card := by
  obtain ⟨t, ht⟩ := fixed
  let I := risk B C A
  let V (c : ↥I) := c.val.vars ∩ Y
  let assign (s : Finset σ) := (t \ Y) ∪ (s ∩ Y)
  let bad (c : ↥I) (s : Finset σ) :=
    ∀ i ∈ c.val.vars, i ∈ A → (i ∈ assign s ↔ i ∈ c.val.neg)
  have dep (c : ↥I) (s u : Finset σ) (he : s ∩ V c = u ∩ V c) : bad c s ↔ bad c u := by
    have hh (i) (hi : i ∈ c.val.vars) : i ∈ assign s ↔ i ∈ assign u := by
      by_cases h : i ∈ Y
      · have hmem : i ∈ s ∩ V c ↔ i ∈ u ∩ V c := by rw [he]
        simpa [V, hi, h, assign] using hmem
      · simp [assign, h]
    exact forall_congr' fun i => forall_congr' fun hi => by simp only [hh i hi]
  have uniq (c : ↥I) (s u : Finset σ) (hs : bad c s) (hu : bad c u) :
      s ∩ V c = u ∩ V c := by
    ext i
    by_cases h : i ∈ V c
    · obtain ⟨hi, hY⟩ := mem_inter.mp h
      simpa [assign, h, hY] using (hs i hi (hy hY)).trans (hu i hi (hy hY)).symm
    · simp [h]
  have blocked (s : Finset σ) : ∃ c, bad c s := by
    by_contra! no
    apply lean
    refine ⟨A, assign s, avoid, touch, ?_⟩
    intro c hc ha
    by_cases h : c ∈ C
    · obtain ⟨i, hi, hA, hn⟩ := ht c h ha
      obtain ⟨hia, hiy⟩ := mem_sdiff.mp hA
      exact ⟨i, hi, hia, by simpa [assign, hiy] using hn⟩
    have hh := no ⟨c, mem_filter.mpr ⟨hc,h,ha⟩⟩
    unfold bad at hh
    push Not at hh
    obtain ⟨i, hi, ha, ho⟩ := hh
    exact ⟨i, hi, ha, by tauto⟩
  obtain ⟨v, hv⟩ := heavy_variable V bad dep uniq (fun c => wide c.val c.property) blocked
  have hY : v ∈ Y := by
    by_contra hn
    simp [V, hn] at hv
    norm_num at hv
  refine ⟨v, hY, ?_⟩
  rw [sum_filter, ← sum_attach]
  rw [sum_filter] at hv
  simpa only [V, mem_inter, hY, and_true, ← attach_eq_univ, I] using hv

end ProofComplexity
