module

public import ProofComplexity.Points

/-! Single-support descent for a connected graph of compatible clause falsifications. -/

@[expose] public section

namespace ProofComplexity
open Submodule Finset

universe u
variable {σ : Type} [DecidableEq σ] {K : Type u} [Field K]
  {F : Set (Clause σ)} {S : Finset σ} {p : Cube σ K}

abbrev Internal (F : Set (Clause σ)) (S : Finset σ) :=
  {c : Clause σ // c ∈ F ∧ c.vars ⊆ S}

def Compatible (c e : Internal F S) : Prop :=
  ∃ t : Finset σ, t ∩ c.val.vars = c.val.neg ∧ t ∩ e.val.vars = e.val.neg

def Connected (F : Set (Clause σ)) (S : Finset σ) : Prop :=
  ∀ c e : Internal F S, Relation.ReflTransGen Compatible c e

/-- All rows supported inside S, including lower rows. -/
noncomputable def confined (K : Type u) [Field K] (F : Set (Clause σ)) (S : Finset σ) :
    Submodule K (Cube σ K) :=
  Submodule.span K {p | ∃ c ∈ F, ∃ A : Finset σ,
    A ∪ c.vars ⊆ S ∧ p = mono K A * ml σ K (poly K c)}

private theorem point_lead (K : Type u) [Field K] (S t : Finset σ) :
    ∃ a : K, a ≠ 0 ∧ point K S t - a • mono K S ∈ sqSpan (ml σ K) S.card := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, one_ne_zero, ?_⟩
    have hz : point K (∅ : Finset σ) t = 1 := by funext x; simp [point]
    simp [hz, mono]
  | insert i S hi ih =>
    obtain ⟨a, ha, h⟩ := ih
    have hx := bit_deg i h
    rw [mul_sub, mul_smul_comm, bit_mono] at hx
    rw [point_insert, card_insert_of_notMem hi]
    split
    · exact ⟨a, ha, hx⟩
    · refine ⟨-a, neg_ne_zero.mpr ha, ?_⟩
      have hp : point K S t ∈ sqSpan (ml σ K) (S.card+1) := by
        refine (Submodule.sub_mem_iff_left _
          (Submodule.smul_mem _ a (mono_mem (Nat.lt_succ_self S.card)))).mp ?_
        apply Submodule.span_mono _ h
        rintro _ ⟨A, hA, rfl⟩
        exact ⟨A, by omega, rfl⟩
      rw [neg_smul, sub_neg_eq_add, sub_add_eq_add_sub, ← sub_sub_eq_add_sub]
      exact Submodule.sub_mem _ hp hx

private noncomputable def fullRow (K : Type u) [Field K] (c : Internal F S) : Cube σ K :=
  mono K (S \ c.val.vars) * ml σ K (poly K c.val)

/-- The same point controls the full rows of both endpoints of an edge. -/
private theorem point_iff_row {U : Submodule K (Cube σ K)}
    (hU : W K F (S.card-1) ≤ U) (c : Internal F S) {t : Finset σ}
    (ht : t ∩ c.val.vars = c.val.neg) :
    point K S t ∈ U ↔ fullRow K c ∈ U := by
  have he : point K S t = point K (S \ c.val.vars) t * ml σ K (poly K c.val) := by
    funext x
    have hx : x ∩ S = t ∩ S ↔
        x ∩ (S \ c.val.vars) = t ∩ (S \ c.val.vars) ∧ x ∩ c.val.vars = c.val.neg := by
      rw [← ht]
      have hc := c.property.2
      simp only [Finset.ext_iff, mem_inter, mem_sdiff, Finset.subset_iff] at hc ⊢
      grind
    by_cases h : x ∩ c.val.vars = c.val.neg <;> simp [point, poly_apply, hx, h]
  have hsmall : ∀ z ∈ sqSpan (ml σ K) (S \ c.val.vars).card,
      z * ml σ K (poly K c.val) ∈ W K F (S.card-1) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨A, hA, rfl⟩ := h
      simp only [ml_X]
      apply W_row c.property.1
      have := card_sdiff_add_card_eq_card c.property.2
      exact (card_union_le _ _).trans (by omega)
    | zero => simp
    | add _ _ _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul _ _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  obtain ⟨a, ha, h⟩ := point_lead K (S \ c.val.vars) t
  have hdiff := hU (hsmall _ h)
  rw [sub_mul, smul_mul_assoc, ← he] at hdiff
  exact ⟨fun hp => (U.smul_mem_iff ha).mp ((U.sub_mem_iff_right hp).mp hdiff),
    fun hr => (U.sub_mem_iff_left (U.smul_mem a hr)).mp hdiff⟩

private theorem confined_le {U : Submodule K (Cube σ K)}
    (hU : W K F (S.card-1) ≤ U) (hrow : ∀ c : Internal F S, fullRow K c ∈ U) :
    confined K F S ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨c, hc, A, hA, rfl⟩
  by_cases h : A ∪ c.vars = S
  · rw [mono_mul_poly]
    split
    · have he : A \ c.vars = S \ c.vars := by rw [← h, union_sdiff_right]
      rw [he]
      exact hrow ⟨c, hc, (subset_union_right.trans hA)⟩
    · exact U.zero_mem
  · have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA, h⟩)
    exact hU (W_row hc (by omega))

private theorem point_not_small [Fintype σ] (K : Type u) [Field K] (S t : Finset σ) :
    point K S t ∉ sqSpan (ml σ K) S.card := by
  obtain ⟨a, ha, h⟩ := point_lead K S t
  intro hp
  have hm := (Submodule.smul_mem_iff _ ha).mp ((Submodule.sub_mem_iff_right _ hp).mp h)
  apply (mono_independent σ K).notMem_span_image (s := {A | A.card < S.card})
    (x := S) (by simp)
  apply Submodule.span_mono _ hm
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨A, hA, by simp [mono]⟩

/-- A connected compatibility graph allows only one full-degree direction
    modulo the lower rows, detected by the coefficient of the monomial on S. -/
theorem connected_descent [Fintype σ] (hc : Connected F S) (hp : p ∈ confined K F S)
    (hdeg : p ∈ sqSpan (ml σ K) S.card) : p ∈ W K F (S.card-1) := by
  by_cases hS : S.card = 0
  · refine confined_le (le_refl _) (fun c => ?_) hp
    apply W_row c.property.1
    rw [sdiff_union_of_subset c.property.2, hS]
  cases isEmpty_or_nonempty (Internal F S) with
  | inl h => exact confined_le (le_refl _) (fun c => isEmptyElim c) hp
  | inr h =>
    obtain ⟨c⟩ := h
    let U := W K F (S.card-1) ⊔ Submodule.span K {point K S c.val.neg}
    have hU : W K F (S.card-1) ≤ U := le_sup_left
    have hall : ∀ e : Internal F S, fullRow K e ∈ U := by
      intro e
      have hpath := hc c e
      induction hpath with
      | refl =>
        apply (point_iff_row hU c (inter_eq_left.mpr c.val.sub)).mp
        exact (show Submodule.span K {point K S c.val.neg} ≤ U from le_sup_right)
          (mem_span_singleton_self _)
      | tail _ hedge ih =>
        obtain ⟨t, ht, ht'⟩ := hedge
        exact (point_iff_row hU _ ht').mp ((point_iff_row hU _ ht).mpr ih)
    obtain ⟨q, hq, z, hz, hsum⟩ := Submodule.mem_sup.mp (confined_le hU hall hp)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hq' : q ∈ sqSpan (ml σ K) S.card := by
      by_cases h : q = 0
      · simp [h]
      have hd := (W_to_PC hq h).degree
      have he := mem_sqSpan (ml σ K) (by simp) (show (rep σ K q).totalDegree < S.card by omega)
      rwa [ml_rep] at he
    rw [← hsum] at hdeg ⊢
    by_cases ha : a = 0
    · simpa [ha]
    exact (point_not_small K S c.val.neg
      ((Submodule.smul_mem_iff _ ha).mp ((Submodule.add_mem_iff_right _ hq').mp hdeg))).elim

end ProofComplexity
