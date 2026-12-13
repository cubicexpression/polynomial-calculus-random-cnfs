module

public import ProofComplexity.Connected
public import ProofComplexity.Lifting

/-! Round 14. Descent on a single support under the incidence cap. -/

@[expose] public section

namespace ProofComplexity

universe u
variable {σ : Type} [DecidableEq σ] {K : Type u} [Field K]
  {F : Finset (Clause σ)} {S : Finset σ} {k r : ℕ} {p : Cube σ K}

/-- Count internal clauses touching each set of at most 2k variables. -/
def IncidenceCap (F : Finset (Clause σ)) (S : Finset σ) (k r : ℕ) : Prop :=
  ∀ U : Finset σ, U.card ≤ 2 * k →
    (F.filter fun c => c.vars ⊆ S ∧ ¬ Disjoint c.vars U).card < r

private theorem disjoint_compatible {G : Set (Clause σ)} {c e : Internal G S}
    (hd : Disjoint c.val.vars e.val.vars) : Compatible c e := by
  refine ⟨c.val.neg ∪ e.val.neg, ?_, ?_⟩ <;> ext i <;>
    simp only [Finset.mem_inter, Finset.mem_union] <;>
    have hc : i ∈ c.val.neg → i ∈ c.val.vars := fun h => c.val.sub h
  all_goals
    have he : i ∈ e.val.neg → i ∈ e.val.vars := fun h => e.val.sub h
    have hn : i ∈ c.val.vars → i ∉ e.val.vars := fun h => Finset.disjoint_left.mp hd h
    tauto

/-- A clause avoiding both chosen supports would connect the two components. -/
theorem disconnected_count (width : ∀ c ∈ F, c.vars.card ≤ k)
    (cap : IncidenceCap F S k r) (hc : ¬ Connected ↑F S) :
    (F.filter fun c => c.vars ⊆ S).card < r := by
  unfold Connected at hc
  push Not at hc
  obtain ⟨c, e, hne⟩ := hc
  let U := c.val.vars ∪ e.val.vars
  have hu : U.card ≤ 2 * k := by
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (width c.val c.property.1) (width e.val e.property.1))
  refine lt_of_le_of_lt (Finset.card_le_card ?_) (cap U hu)
  intro a ha
  obtain ⟨ha, hs⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨ha, hs, ?_⟩
  intro hd
  let b : Internal ↑F S := ⟨a, ha, hs⟩
  have h₁ : Compatible c b := disjoint_compatible (hd.mono_right Finset.subset_union_left).symm
  have h₂ : Compatible b e := disjoint_compatible (hd.mono_right Finset.subset_union_right)
  exact hne ((Relation.ReflTransGen.single h₁).tail h₂)

theorem disconnected_descent (width : ∀ c ∈ F, c.vars.card ≤ k)
    (cap : IncidenceCap F S k r) (hs : r < S.card) (hc : ¬ Connected ↑F S)
    (hp : p ∈ confined K ↑F S) (hdeg : p ∈ sqSpan (ml σ K) (S.card-r)) :
    p ∈ W K ↑F (S.card-1) := by
  let A := F.filter fun c => c.vars ⊆ S
  have ha : A.card < r := disconnected_count width cap hc
  have hv (t : Finset σ) (ht : ∀ c ∈ A, t ∩ c.vars ≠ c.neg) : p t = 0 := by
    clear hdeg
    induction hp using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨c, hF, B, hB, rfl⟩ := h
      have hA : c ∈ A := Finset.mem_filter.mpr ⟨hF, Finset.subset_union_right.trans hB⟩
      simp [poly_apply, ht c hA]
    | zero => rfl
    | add _ _ _ _ hx hy => simp [hx, hy]
    | smul _ _ _ hx => simp [hx]
  rw [show S.card-r = S.card-r-1+1 by omega] at hdeg
  have h := semantic_lifting A hdeg hv
  exact W_mono (by omega) (W_subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)) h)

/-- The strict cutoff means degree at most |S| - r - 1. The entire input
    combination, including its lower rows, must be confined to S. -/
theorem local_descent [Fintype σ] (K : Type u) [Field K]
    (width : ∀ c ∈ F, c.vars.card ≤ k)
    (cap : IncidenceCap F S k r) (hs : r < S.card) :
    confined K ↑F S ⊓ sqSpan (ml σ K) (S.card-r) ≤ W K ↑F (S.card-1) := by
  rintro p ⟨hp, hd⟩
  by_cases hc : Connected ↑F S
  · have hle : sqSpan (ml σ K) (S.card-r) ≤ sqSpan (ml σ K) S.card := by
      rw [← flag_deg, ← flag_deg]
      exact flag_mono σ K (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    exact connected_descent hc hp (hle hd)
  · exact disconnected_descent width cap hs hc hp hd

/-- Bounding the occurrence count for each variable controls every support. -/
theorem incidence_of_occurrence {m : ℕ}
    (occ : ∀ i : σ, (F.filter fun c => i ∈ c.vars).card ≤ m)
    (bound : 2 * k * m < r) : IncidenceCap F S k r := by
  classical
  intro U hu
  let rows (i : σ) := F.filter fun c => i ∈ c.vars
  have h := Finset.card_biUnion_le_card_mul U rows m (fun i _ => occ i)
  refine lt_of_le_of_lt (Finset.card_le_card ?_) ((h.trans (Nat.mul_le_mul_right m hu)).trans_lt bound)
  intro c hc
  obtain ⟨hf, _, hn⟩ := Finset.mem_filter.mp hc
  obtain ⟨i, hi, hu⟩ := Finset.not_disjoint_iff.mp hn
  exact Finset.mem_biUnion.mpr ⟨i, hu, Finset.mem_filter.mpr ⟨hf, hi⟩⟩

/-- A disjoint padding block preserves the common occurrence bound, so the
    combined formula has local descent on every support of size above r. -/
theorem padded_local_descent [Fintype σ] (K : Type u) [Field K]
    {B P : Finset (Clause σ)} {Y : Finset σ} {m : ℕ}
    (hb : ∀ c ∈ B, Disjoint c.vars Y) (hp : ∀ c ∈ P, c.vars ⊆ Y)
    (width : ∀ c ∈ (↑B ∪ ↑P : Set (Clause σ)), c.vars.card ≤ k)
    (occB : ∀ i : σ, (B.filter fun c => i ∈ c.vars).card ≤ m)
    (occP : ∀ i : σ, (P.filter fun c => i ∈ c.vars).card ≤ m)
    (bound : 2 * k * m < r) (hs : r < S.card) :
    confined K (↑B ∪ ↑P) S ⊓ sqSpan (ml σ K) (S.card-r) ≤ W K (↑B ∪ ↑P) (S.card-1) := by
  classical
  rw [← Finset.coe_union] at width ⊢
  refine local_descent K width (incidence_of_occurrence ?_ bound) hs
  intro i
  by_cases hi : i ∈ Y
  · refine (Finset.card_le_card ?_).trans (occP i)
    intro c hc
    obtain ⟨h, hv⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨(Finset.mem_union.mp h).resolve_left
      (fun hB => Finset.disjoint_left.mp (hb c hB) hv hi), hv⟩
  · refine (Finset.card_le_card ?_).trans (occB i)
    intro c hc
    obtain ⟨h, hv⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨(Finset.mem_union.mp h).resolve_right
      (fun hP => hi (hp c hP hv)), hv⟩

end ProofComplexity
