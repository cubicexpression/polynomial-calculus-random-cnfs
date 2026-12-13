module

public import ProofComplexity.Clauses
public import Mathlib.Combinatorics.Hall.Finite

/-! Matching, freezing and local restart on indexed rows, rounds 7–11. -/

@[expose] public section
namespace ProofComplexity
open Finset

variable {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
  {var : ι → Finset σ} {C D E : Finset ι} {V U R : Finset σ} {c : ι} {v : σ}

/-- A bijection onto the listed variables, also for empty prefixes. -/
def Matches (var : ι → Finset σ) (C : Finset ι) (V : Finset σ) : Prop :=
  C.card = V.card ∧ ∃ f : ↥C → σ, Function.Injective f ∧ ∀ i, f i ∈ V ∩ var i.val

private def Feasible (var : ι → Finset σ) (C : Finset ι) (V : Finset σ) : Prop :=
  ∀ A ⊆ C, A.card ≤ (V ∩ A.biUnion var).card

private theorem Feasible.matches (h : Feasible var C V) (hcard : C.card = V.card) :
    Matches var C V := by
  refine ⟨hcard, (all_card_le_biUnion_card_iff_existsInjective' _).mp ?_⟩
  intro A
  have hs : A.image Subtype.val ⊆ C := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact i.property
  have he : A.biUnion (fun i => V ∩ var i.val) = V ∩ (A.image Subtype.val).biUnion var := by
    ext x
    simp only [mem_biUnion, mem_image, mem_inter]
    grind
  rw [he, ← card_image_of_injective A Subtype.coe_injective]
  exact h _ hs

omit [DecidableEq ι] in
private theorem Matches.hall (h : Matches var C V) : Feasible var C V := by
  obtain ⟨_, f, hf, hed⟩ := h
  intro A hA
  let g (i : ↥A) := f ⟨i.val, hA i.property⟩
  have hg : Function.Injective g :=
    fun _ _ he => Subtype.ext (congrArg (fun i : ↥C => i.val) (hf he))
  rw [← card_attach (s := A), ← card_image_of_injective _ hg]
  apply card_le_card
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨hv, hi⟩ := mem_inter.mp (hed ⟨i.val, hA i.property⟩)
  exact mem_inter.mpr ⟨hv, mem_biUnion.mpr ⟨i.val, i.property, hi⟩⟩

theorem Matches.empty (var : ι → Finset σ) : Matches var ∅ ∅ := by
  apply Feasible.matches
  simp [Feasible]
  rfl

theorem Matches.sat {T V : Finset σ} {C : Finset (Clause σ)}
    (h : Matches (fun c => c.vars \ T) C V) :
    ∃ t : Finset σ, ∀ c ∈ C, ∃ i ∈ V ∩ c.vars, ¬ (i ∈ t ↔ i ∈ c.neg) := by
  classical
  obtain ⟨_, f, hf, he⟩ := h
  let t := (C.attach.filter fun a => f a ∉ a.val.neg).image f
  refine ⟨t, fun c hc => ?_⟩
  let a : ↥C := ⟨c, hc⟩
  obtain ⟨hv, hi⟩ := mem_inter.mp (he a)
  refine ⟨f a, mem_inter.mpr ⟨hv, (mem_sdiff.mp hi).1⟩, ?_⟩
  have ht : f a ∈ t ↔ f a ∉ c.neg := by simp [t, hf.eq_iff, a]
  rw [ht]
  exact not_iff_self

theorem Matches.active (h : Matches var C V) (hE : E ⊆ C) (hR : R ⊆ V)
    (hmatch : Matches var E R) (hclose : E.biUnion var ⊆ R) :
    Matches var (C \ E) (V \ R) := by
  apply Feasible.matches
  · intro A hA
    have hd : Disjoint A E := disjoint_left.mpr fun _ ha => (mem_sdiff.mp (hA ha)).2
    have hu := h.hall (A ∪ E) (union_subset (hA.trans sdiff_subset) hE)
    rw [card_union_of_disjoint hd, union_biUnion] at hu
    have hs : V ∩ (A.biUnion var ∪ E.biUnion var) ⊆ (V \ R) ∩ A.biUnion var ∪ R := by
      simp only [subset_iff, mem_inter, mem_sdiff, mem_union] at hclose ⊢
      grind
    have hle := hu.trans ((card_le_card hs).trans (card_union_le _ _))
    rw [hmatch.1] at hle
    exact Nat.le_of_add_le_add_right hle
  · rw [card_sdiff_of_subset hE, card_sdiff_of_subset hR, h.1, hmatch.1]

theorem Matches.union (h : Matches var C V) (g : Matches var D U)
    (hd : Disjoint C D) (hu : Disjoint V U) : Matches var (C ∪ D) (V ∪ U) := by
  apply Feasible.matches
  · intro A hA
    have hle := Nat.add_le_add (h.hall (A ∩ C) inter_subset_right)
      (g.hall (A ∩ D) inter_subset_right)
    have ha : A ∩ C ∪ A ∩ D = A := by
      simp only [subset_iff, Finset.ext_iff, mem_inter, mem_union] at hA ⊢
      grind
    rw [← card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right), ha,
      ← card_union_of_disjoint (hu.mono inter_subset_left inter_subset_left)] at hle
    refine hle.trans (card_le_card ?_)
    exact union_subset
      (inter_subset_inter subset_union_left (biUnion_subset_biUnion_of_subset_left _ inter_subset_left))
      (inter_subset_inter subset_union_right (biUnion_subset_biUnion_of_subset_left _ inter_subset_left))
  · rw [card_union_of_disjoint hd, card_union_of_disjoint hu, h.1, g.1]

theorem Matches.insert (h : Matches var C V) (hc : c ∉ C) (hv : v ∉ V) (he : v ∈ var c) :
    Matches var (insert c C) (insert v V) := by
  have hs : Matches var {c} {v} :=
    ⟨by simp, fun _ => v, fun i j _ => Subtype.ext (by simp [mem_singleton.mp i.property,
      mem_singleton.mp j.property]), fun i => by simp [mem_singleton.mp i.property, he]⟩
  simpa using hs.union h (by simpa using hc) (by simpa using hv)

private theorem neighbor_submodular (var : ι → Finset σ) (U : Finset σ) (A B : Finset ι) :
    (U ∩ (A ∪ B).biUnion var).card + (U ∩ (A ∩ B).biUnion var).card ≤
      (U ∩ A.biUnion var).card + (U ∩ B.biUnion var).card := by
  rw [← card_union_add_card_inter (U ∩ A.biUnion var) (U ∩ B.biUnion var), union_biUnion]
  apply Nat.add_le_add
  · apply card_le_card
    simp only [subset_iff, mem_union, mem_inter]
    grind
  · exact card_le_card (subset_inter
      (inter_subset_inter (Subset.refl _) (biUnion_subset_biUnion_of_subset_left _ inter_subset_left))
      (inter_subset_inter (Subset.refl _) (biUnion_subset_biUnion_of_subset_left _ inter_subset_right)))

private theorem Matches.loss_one (h : Matches var C V) {A : Finset ι} (ha : A ⊆ Insert.insert c C) :
    A.card ≤ (V ∩ A.biUnion var).card + 1 := by
  have hs : A.erase c ⊆ C := by
    simp only [subset_iff, mem_erase, mem_insert] at ha ⊢
    grind
  have hle := (h.hall _ hs).trans (card_le_card (inter_subset_inter (Subset.refl V)
    (biUnion_subset_biUnion_of_subset_left var (erase_subset c A))))
  by_cases hc : c ∈ A
  · rw [← card_erase_add_one hc]
    exact Nat.succ_le_succ hle
  · rw [erase_eq_of_notMem hc] at hle
    exact Nat.le_succ_of_le hle

/-- With one extra row, deficient sets are closed under intersection.
    A new neighbor of a smallest such set repairs every deficit at once. -/
private theorem Matches.augment (h : Matches var C V) (hc : c ∉ C)
    (hu : Feasible var (Insert.insert c C) U) :
    ∃ v ∈ U \ V, Matches var (Insert.insert c C) (Insert.insert v V) := by
  let D := Insert.insert c C
  let bad := D.powerset.filter fun A => (V ∩ A.biUnion var).card < A.card
  have hd : D ∈ bad := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), ?_⟩
    apply (card_le_card inter_subset_left).trans_lt
    unfold D
    rw [card_insert_of_notMem hc, h.1]
    exact Nat.lt_succ_self _
  obtain ⟨A, ha, hmin⟩ := exists_min_image bad card ⟨D, hd⟩
  obtain ⟨ha, hb⟩ := mem_filter.mp ha
  have haD := mem_powerset.mp ha
  obtain ⟨v, hv, hn⟩ := exists_mem_notMem_of_card_lt_card (hb.trans_le (hu A haD))
  obtain ⟨hvu, hva⟩ := mem_inter.mp hv
  have hnv : v ∉ V := fun hv => hn (mem_inter.mpr ⟨hv, hva⟩)
  refine ⟨v, mem_sdiff.mpr ⟨hvu, hnv⟩, Feasible.matches ?_ ?_⟩
  · intro B hB
    by_cases hgood : B.card ≤ (V ∩ B.biUnion var).card
    · exact hgood.trans (card_le_card (inter_subset_inter (subset_insert _ _) (Subset.refl _)))
    have hi : A ∩ B ∈ bad := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_left.trans haD), ?_⟩
      have h₁ := h.loss_one (union_subset haD hB)
      have h₂ := neighbor_submodular var V A B
      have h₃ := card_union_add_card_inter A B
      omega
    have hae := eq_of_subset_of_card_le inter_subset_left (hmin _ hi)
    have hvb := biUnion_subset_biUnion_of_subset_left var
      (show A ⊆ B by exact hae ▸ (inter_subset_right : A ∩ B ⊆ B)) hva
    rw [insert_inter_of_mem hvb, card_insert_of_notMem (fun hv => hnv (mem_inter.mp hv).1)]
    exact h.loss_one hB
  · rw [card_insert_of_notMem hc, card_insert_of_notMem hnv, h.1]

/-- A failed augmentation closes a strictly larger set of frozen variables.
    The unused row stays unused and all its neighbors are frozen. -/
theorem augment_or_freeze (h : Matches var C V) (hE : E ⊆ C) (hR : R ⊆ V)
    (hmatch : Matches var E R) (hclose : E.biUnion var ⊆ R)
    (hc : c ∉ C) (ht : ¬ var c ⊆ R) (hV : V ⊆ U) (hU : (insert c C).biUnion var ⊆ U) :
    (∃ v ∈ U \ V, Matches var (insert c C) (insert v V)) ∨
    (∃ E' ⊆ C, ∃ R' ⊆ V, E ⊆ E' ∧ R ⊂ R' ∧ Matches var E' R' ∧
      E'.biUnion var ⊆ R' ∧ var c ⊆ R') := by
  by_cases ok : Feasible var (insert c C) U
  · exact Or.inl (h.augment hc ok)
  right
  unfold Feasible at ok
  push Not at ok
  obtain ⟨B, hB, hb⟩ := ok
  let A := B ∪ E
  have ha : A ⊆ insert c C := union_subset hB (hE.trans (subset_insert _ _))
  have hbad : (A.biUnion var).card < A.card := by
    have hsub := (biUnion_subset_biUnion_of_subset_left var ha).trans hU
    have hi : B ∩ E ⊆ C := inter_subset_right.trans hE
    have h₁ := (h.hall _ hi).trans (card_le_card (inter_subset_inter hV (Subset.refl _)))
    have h₂ : (U ∩ E.biUnion var).card ≤ E.card := by
      rw [inter_eq_right.mpr (hclose.trans (hR.trans hV)), hmatch.1]
      exact card_le_card hclose
    have h₃ := neighbor_submodular var U B E
    have h₄ := card_union_add_card_inter B E
    rw [inter_eq_right.mpr hsub] at h₃
    unfold A at h₃ ⊢
    omega
  have hca : c ∈ A := by
    by_contra hn
    have hs : A ⊆ C := by
      simp only [subset_iff, mem_insert] at ha ⊢
      grind
    exact hbad.not_ge ((h.hall _ hs).trans (card_le_card inter_subset_right))
  have hs : A.erase c ⊆ C := by
    simp only [subset_iff, mem_erase, mem_insert] at ha ⊢
    grind
  have hsub := biUnion_subset_biUnion_of_subset_left var (erase_subset c A)
  have he := eq_of_subset_of_card_le (inter_subset_right.trans hsub)
    ((show (A.biUnion var).card ≤ (A.erase c).card by
      have := card_erase_add_one hca; omega).trans (h.hall _ hs))
  have hv : A.biUnion var ⊆ V := he ▸ inter_subset_left
  have hR' : R ⊆ A.biUnion var := by
    have hr := eq_of_subset_of_card_le inter_subset_left
      (hmatch.1.ge.trans (hmatch.hall E (Subset.refl _)))
    exact hr ▸ inter_subset_right.trans (biUnion_subset_biUnion_of_subset_left var subset_union_right)
  have hcv := subset_biUnion_of_mem var hca
  refine ⟨A.erase c, hs, A.biUnion var, hv, ?_, ⟨hR', fun h' => ht (hcv.trans h')⟩,
    Feasible.matches ?_ ?_, hsub, hcv⟩
  · intro e he
    exact mem_erase.mpr ⟨fun h' => hc (h' ▸ hE he), mem_union_right _ he⟩
  · intro X hx
    have hn := (biUnion_subset_biUnion_of_subset_left var hx).trans hsub
    rw [inter_eq_right.mpr hn]
    exact (h.hall _ (hx.trans hs)).trans (card_le_card inter_subset_right)
  · have hh := h.hall _ hs
    rw [he] at hh
    have := card_erase_add_one hca
    omega

private theorem extend_inside (h : Matches var E R) (hR : R ⊆ V)
    (hE : E ⊆ C) (hC : Feasible var C V) :
    ∃ W ⊆ V, R ⊆ W ∧ Matches var C W := by
  suffices ∀ A ⊆ C \ E, ∃ W ⊆ V, R ⊆ W ∧ Matches var (A ∪ E) W by
    simpa only [sdiff_union_of_subset hE] using this _ (Subset.refl _)
  intro A
  induction A using Finset.induction_on with
  | empty => exact fun _ => ⟨R, hR, Subset.refl _, by simpa using h⟩
  | insert c A hc ih =>
    intro ha
    obtain ⟨W, hw, hr, hm⟩ := ih ((subset_insert _ _).trans ha)
    have hn : c ∉ A ∪ E := notMem_union.mpr ⟨hc, (mem_sdiff.mp (ha (mem_insert_self _ _))).2⟩
    rw [insert_union]
    have hs : insert c (A ∪ E) ⊆ C := by
      rw [← insert_union]
      exact union_subset (ha.trans sdiff_subset) hE
    obtain ⟨v, hv, hnew⟩ := hm.augment hn (U := V) (fun _ hx => hC _ (hx.trans hs))
    exact ⟨insert v W, insert_subset (mem_sdiff.mp hv).1 hw, hr.trans (subset_insert _ _), hnew⟩

/-- C,V are the full prefix, E,R the stored prefix before the block.
    The rows D of the block switch to fresh endpoints X. All old omissions
    are in the block, even if the two stored matchings disagree. -/
theorem local_rematch {X : Finset σ} (h : Matches var C V) (hpre : Matches var E R)
    (hswitch : Matches var D X) (hD : D ⊆ C) (hE : E ⊆ C \ D)
    (hR : R ⊆ V) (hX : Disjoint X V) :
    ∃ W, Matches var C W ∧ R ⊆ W ∧ W \ V = X ∧
      V \ W ⊆ V \ R ∧ (V \ W).card = D.card := by
  obtain ⟨Y, hy, hr, hm⟩ := extend_inside hpre hR hE
    (fun _ hs => h.hall _ (hs.trans sdiff_subset))
  have hnew := hm.union hswitch disjoint_sdiff_self_left (hX.symm.mono_left hy)
  rw [sdiff_union_of_subset hD] at hnew
  have hr' : R ⊆ Y ∪ X := hr.trans subset_union_left
  have hx : (Y ∪ X) \ V = X := by
    ext v
    simp only [mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_left (fun hv => h.2 (hy hv)),
      fun hv => ⟨Or.inr hv, disjoint_left.mp hX hv⟩⟩
  refine ⟨Y ∪ X, hnew, hr', hx, sdiff_subset_sdiff (Subset.refl V) hr', ?_⟩
  have h₁ := card_sdiff_add_card_inter (Y ∪ X) V
  have h₂ := card_sdiff_add_card_inter V (Y ∪ X)
  rw [hx, inter_comm, ← hswitch.1, ← hnew.1, h.1] at h₁
  omega

/-- The continuation may use any l new endpoints. It cannot undo more
    than l of the 4l omissions, and adds at most 5l variables in total. -/
theorem switch_bounds {W Z : Finset σ} {l : ℕ} (hR : R ⊆ W) (hW : W ⊆ Z)
    (homit : (V \ W).card = 4*l) (hsize : W.card = V.card)
    (hsteps : Z.card = V.card + l) :
    V \ Z ⊆ V \ R ∧ 3*l ≤ (V \ Z).card ∧ (Z \ V).card ≤ 5*l := by
  have hsub : V \ W ⊆ (V \ Z) ∪ (Z \ W) := by
    simp only [subset_iff, mem_union, mem_sdiff]
    grind
  have hlow := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_sdiff_of_subset hW] at hlow
  have h₁ := card_sdiff_add_card_inter V W
  have h₂ := card_sdiff_add_card_inter Z V
  rw [inter_comm] at h₂
  have hi := card_le_card (inter_subset_inter (Subset.refl V) hW)
  exact ⟨sdiff_subset_sdiff (Subset.refl V) (hR.trans hW), by omega, by omega⟩

end ProofComplexity
