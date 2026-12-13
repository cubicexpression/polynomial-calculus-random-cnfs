module

public import ProofComplexity.Restriction
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

namespace ProofComplexity

universe u
variable {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type u} [Field K]
  {B : Finset (Clause σ)} {S : Finset σ}

/-- Assign distinct variables outside S to satisfy the clauses of B. -/
private theorem hall_assignment
    (hall : ∀ H ⊆ B, H.card ≤ (H.biUnion Clause.vars \ S).card) :
    ∃ t : Finset σ, ∀ c ∈ B, ∃ i ∈ c.vars, i ∉ S ∧ ¬ (i ∈ t ↔ i ∈ c.neg) := by
  classical
  let vars (c : ↥B) := c.val.vars \ S
  have h : ∀ H : Finset ↥B, H.card ≤ (H.biUnion vars).card := by
    intro H
    have sub : H.image Subtype.val ⊆ B := by
      intro c hc
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
      exact a.property
    have he : H.biUnion vars = (H.image Subtype.val).biUnion Clause.vars \ S := by
      ext i
      simp only [vars, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff]
      grind
    rw [he, ← Finset.card_image_of_injective H Subtype.coe_injective]
    exact hall _ sub
  obtain ⟨f, inj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' vars).mp h
  let t := Finset.univ.filter fun i => ∃ a : ↥B, f a = i ∧ i ∉ a.val.neg
  refine ⟨t, ?_⟩
  intro c hc
  let a : ↥B := ⟨c, hc⟩
  obtain ⟨hv, hs⟩ := Finset.mem_sdiff.mp (hf a)
  refine ⟨f a, hv, hs, ?_⟩
  have ht : f a ∈ t ↔ f a ∉ c.neg := by simp [t, inj.eq_iff, a, hc]
  rw [ht]
  exact not_iff_self

theorem sat_of_hall (hall : ∀ H ⊆ B, H.card ≤ (H.biUnion Clause.vars).card) :
    Sat (B : Set (Clause σ)) := by
  obtain ⟨t, ht⟩ := hall_assignment (B := B) (S := ∅) (by simpa using hall)
  refine ⟨t, ?_⟩
  intro c hc he
  obtain ⟨i, hi, _, hn⟩ := ht c hc
  apply hn
  rw [← he]
  simp [hi]

def Witness (K : Type u) [Field K] (B : Finset (Clause σ)) (S : Finset σ) : Prop :=
  ∃ p, Pivot (flag σ K) (coef σ K) (J K) (↑B) (monRank S) p

theorem not_witness_empty : ¬ Witness K (∅ : Finset (Clause σ)) S := by
  rintro ⟨p, hp, _, hc⟩
  change p ∈ Ideal.span ((ml σ K) '' inputs K (↑(∅ : Finset (Clause σ)))) at hp
  simp only [Finset.coe_empty, inputs, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hp
  rw [hp, map_zero] at hc
  exact zero_ne_one hc

/-- A largest deficient subset leaves a matchable remainder outside its variables and S. -/
theorem minimal_deficiency (hw : Witness K B S) (hmin : ∀ E ⊂ B, ¬ Witness K E S) :
    (B.biUnion Clause.vars \ S).card < B.card := by
  classical
  let L := B.powerset.filter fun E => E = ∅ ∨ (E.biUnion Clause.vars \ S).card < E.card
  have hne : L.Nonempty := ⟨∅, by simp [L]⟩
  obtain ⟨E, hE, hmax⟩ := Finset.exists_max_image L Finset.card hne
  obtain ⟨hsub, hdef⟩ := Finset.mem_filter.mp hE
  rw [Finset.mem_powerset] at hsub
  let T := S ∪ E.biUnion Clause.vars
  have hall : ∀ H ⊆ B \ E, H.card ≤ (H.biUnion Clause.vars \ T).card := by
    intro H hH
    by_contra! hbad
    have hd : Disjoint E H :=
      Finset.disjoint_left.mpr fun _ he hh => (Finset.mem_sdiff.mp (hH hh)).2 he
    have he : (E.biUnion Clause.vars \ S).card ≤ E.card := by
      rcases hdef with rfl | h
      · simp
      · exact h.le
    have hs : (E ∪ H).biUnion Clause.vars \ S ⊆
        (E.biUnion Clause.vars \ S) ∪ (H.biUnion Clause.vars \ T) := by
      simp only [T, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion]
      grind
    have hu : E ∪ H ∈ L := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset hsub (hH.trans Finset.sdiff_subset)), Or.inr ?_⟩
      rw [Finset.card_union_of_disjoint hd]
      exact ((Finset.card_le_card hs).trans (Finset.card_union_le _ _)).trans_lt
        (Nat.add_lt_add_of_le_of_lt he hbad)
    have hc := hmax _ hu
    rw [Finset.card_union_of_disjoint hd] at hc
    omega
  obtain ⟨t, ht⟩ := hall_assignment hall
  have hwE : Witness K E S := by
    obtain ⟨p, hp⟩ := hw
    refine ⟨_, restrict_pivot (A := Tᶜ) (B := t) ?_ ?_ ?_ hp⟩
    · exact Finset.disjoint_left.mpr fun _ hi ht' =>
        Finset.mem_compl.mp ht' (Finset.mem_union_left _ hi)
    · intro c hc
      exact Finset.disjoint_left.mpr fun _ hi ht' =>
        Finset.mem_compl.mp ht' (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, hi⟩))
    · intro c hc
      obtain ⟨i, hi, hn, hm⟩ := ht c (Finset.mem_sdiff.mpr hc)
      exact ⟨i, hi, Finset.mem_compl.mpr hn, hm⟩
  have he : E = B := by
    by_contra h
    exact hmin E (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, h⟩) hwE
  subst E
  rcases hdef with h | h
  · rw [h] at hw
    exact (not_witness_empty hw).elim
  · exact h

end ProofComplexity
