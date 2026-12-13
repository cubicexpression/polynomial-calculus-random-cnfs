module

public import ProofComplexity.Hall
public import ProofComplexity.Pair

@[expose] public section

namespace ProofComplexity
open scoped Classical

universe u
variable {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type u} [Field K]
  {F : Finset (Clause σ)} {S : Finset σ} {d L s : ℕ}

def MinimalWitness (K : Type u) [Field K] (B : Finset (Clause σ)) (S : Finset σ) : Prop :=
  Witness K B S ∧ ∀ E ⊂ B, ¬ Witness K E S

theorem exists_minimal_witness (h : Witness K F S) :
    ∃ B ⊆ F, MinimalWitness K B S := by
  let W := F.powerset.filter fun B => Witness K B S
  have hne : W.Nonempty := ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl), h⟩⟩
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image W Finset.card hne
  obtain ⟨hs, hw⟩ := Finset.mem_filter.mp hB
  rw [Finset.mem_powerset] at hs
  refine ⟨B, hs, hw, ?_⟩
  intro E he hwE
  exact (Finset.card_lt_card he).not_ge (hmin E
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (he.1.trans hs), hwE⟩))

/-- It suffices to return every inclusion-minimal witness inside a permitted pair. -/
private theorem finite_pair_no_refutation (good : Finset (Clause σ) → Prop)
    (single : ∀ c ∈ F, good {c})
    (sat : ∀ A ⊆ F, good A → Sat (A : Set (Clause σ)))
    (ret : ∀ P ⊆ F, good P → ∀ Q ⊆ F, good Q → ∀ B ⊆ P ∪ Q,
      ∀ T : Finset σ, T.card ≤ d → MinimalWitness K B T → good B) :
    ¬ PC (inputs K (F : Set (Clause σ))) d 1 := by
  let G := {A : Set (Clause σ) | ∃ P ⊆ F, good P ∧ A = ↑P}
  apply contained_no_refutation (G := G)
  · intro c hc
    exact ⟨{c}, Finset.singleton_subset_iff.mpr hc, single c hc, by simp⟩
  · rintro _ ⟨A, ha, hg, rfl⟩
    exact sat A ha hg
  rintro n hn _ ⟨P, hp, gp, rfl⟩ _ ⟨Q, hq, gq, rfl⟩ p h
  have hex : ∃ T : Finset σ, monRank T = n := by
    by_contra! hn'
    have hc := h.2.2
    simp [coef, hn'] at hc
  obtain ⟨T, rfl⟩ := hex
  have hd := Nat.le_of_lt_succ ((monRank_lt_degree T (d+1)).mp hn)
  rw [← Finset.coe_union] at h ⊢
  obtain ⟨B, hb, hm⟩ := exists_minimal_witness (K := K) (F := P ∪ Q) (S := T) ⟨p, h⟩
  have gb := ret P hp gp Q hq gq B hb T hd hm
  exact ⟨↑B, ⟨B, hb.trans (Finset.union_subset hp hq), gb, rfl⟩, Finset.coe_subset.mpr hb, hm.1⟩

/-- Round 13. A union of two allowed sets contains at most 2L clauses. -/
theorem no_medium_no_refutation (hL : 1 ≤ L)
    (sat : ∀ B ⊆ F, B.card ≤ L → Sat (B : Set (Clause σ)))
    (exclude : ∀ B ⊆ F, L < B.card → B.card ≤ 2 * L →
      ∀ T : Finset σ, T.card ≤ d → ¬ MinimalWitness K B T) :
    ¬ PC (inputs K (F : Set (Clause σ))) d 1 := by
  refine finite_pair_no_refutation (fun B => B.card ≤ L) (by simpa using fun _ _ => hL) sat ?_
  intro P hp gp Q hq gq B hb T hd hm
  have hc := (Finset.card_le_card hb).trans (Finset.card_union_le P Q)
  exact le_of_not_gt fun hl =>
    exclude B (hb.trans (Finset.union_subset hp hq)) hl (by omega) T hd hm

/-- Round 2, condition (1). Shared clauses go to the first part. -/
theorem partition_no_refutation (K : Type u) [Field K] (hs : 1 < s)
    (width : ∀ c ∈ F, c.vars.card ≤ d)
    (sat : ∀ B ⊆ F, B.card < s → Sat (B : Set (Clause σ)))
    (exclude : ∀ B ⊆ F, s ≤ B.card → B.card ≤ 2 * s →
      (B.biUnion Clause.vars).card ≤ d + B.card →
      ∀ A C : Finset (Clause σ), Disjoint A C → B = A ∪ C →
        (A.biUnion Clause.vars).card ≤ d + s → (C.biUnion Clause.vars).card ≤ d + s → False) :
    ¬ PC (inputs K (F : Set (Clause σ))) d 1 := by
  refine finite_pair_no_refutation
    (fun B => B.card < s ∧ (B.biUnion Clause.vars).card ≤ d + s) ?_
    (fun B hb gb => sat B hb gb.1) ?_
  · intro c hc
    simp [hs, (width c hc).trans (Nat.le_add_right d s)]
  intro P hp gp Q hq gq B hb T hd hm
  have hdef := minimal_deficiency hm.1 hm.2
  have hN : (B.biUnion Clause.vars).card < d + B.card := by
    have := Finset.card_le_card_sdiff_add_card (s := B.biUnion Clause.vars) (t := T)
    omega
  have hsmall : B.card < s := by
    by_contra! hlarge
    have hc := (Finset.card_le_card hb).trans (Finset.card_union_le P Q)
    have hC : B \ P ⊆ Q := by
      intro c h
      obtain ⟨hcB, hn⟩ := Finset.mem_sdiff.mp h
      exact (Finset.mem_union.mp (hb hcB)).resolve_left hn
    refine exclude B (hb.trans (Finset.union_subset hp hq)) hlarge (by omega) hN.le
      (B ∩ P) (B \ P) ?_ ?_ ?_ ?_
    · exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
        (Finset.mem_sdiff.mp h₂).2 (Finset.mem_inter.mp h₁).2
    · ext c
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    · exact (Finset.card_le_card
        (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_right)).trans gp.2
    · exact (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ hC)).trans gq.2
  exact ⟨hsmall, by omega⟩

end ProofComplexity
