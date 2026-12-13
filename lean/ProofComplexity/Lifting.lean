module

public import ProofComplexity.Static
public import ProofComplexity.Difference
public import ProofComplexity.Restriction

/-! Static lifting from vanishing on solutions, round 14. -/

@[expose] public section
namespace ProofComplexity
open scoped Classical

universe u
variable {σ : Type} [DecidableEq σ] {K : Type u} [Field K]
  {F : Finset (Clause σ)} {i : σ} {b : Bool} {a : ℕ} {f : Cube σ K}

private def dropVar (i : σ) (c : Clause σ) : Clause σ :=
  ⟨c.vars.erase i, c.neg.erase i, Finset.erase_subset_erase i c.sub⟩

private def survives (i : σ) (b : Bool) (c : Clause σ) : Prop :=
  i ∈ c.vars → (b = true ↔ i ∈ c.neg)

private noncomputable def branch (F : Finset (Clause σ)) (i : σ) (b : Bool) :=
  (F.filter (survives i b)).image (dropVar i)

private theorem branch_le (F : Finset (Clause σ)) (i : σ) (b : Bool) :
    (branch F i b).card ≤ F.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

private theorem branch_lt {c : Clause σ} (hc : c ∈ F) (h : ¬ survives i b c) :
    (branch F i b).card < F.card :=
  Finset.card_image_le.trans_lt (Finset.card_lt_card
    ⟨Finset.filter_subset _ _, fun he => h (Finset.mem_filter.mp (he hc)).2⟩)

private def fixBit (i : σ) (b : Bool) (t : Finset σ) : Finset σ :=
  if b then insert i t else t.erase i

private noncomputable def slice (i : σ) (b : Bool) : Cube σ K →ₐ[K] Cube σ K :=
  restrictCube K {i} (if b then {i} else ∅)

private theorem slice_apply (f : Cube σ K) (i : σ) (b : Bool) (t : Finset σ) :
    slice i b f t = f (fixBit i b t) := by
  cases b <;> simp [slice, restrict_apply, fixBit, Finset.sdiff_singleton_eq_erase,
    Finset.insert_erase_eq_insert]

private theorem slice_deg (i : σ) (b : Bool) (hf : f ∈ sqSpan (ml σ K) a) :
    slice i b f ∈ sqSpan (ml σ K) a := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s, hs, rfl⟩ := h
    simp only [ml_X]
    rw [← mono, slice]
    generalize (if b then ({i} : Finset σ) else ∅) = B
    rw [restrict_mono]
    split
    · exact mono_mem ((Finset.card_le_card Finset.sdiff_subset).trans_lt hs)
    · simp
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

private theorem falsified (c : Clause σ) (i : σ) (b : Bool) (t : Finset σ) :
    fixBit i b t ∩ c.vars = c.neg ↔
      survives i b c ∧ t ∩ (dropVar i c).vars = (dropVar i c).neg := by
  have hn : i ∈ c.neg → i ∈ c.vars := fun h => c.sub h
  cases b <;> simp only [fixBit, survives, dropVar, Finset.ext_iff, Finset.mem_inter,
    Finset.mem_insert, Finset.mem_erase, Bool.false_eq_true, ite_false, ite_true] <;> grind

private theorem fix_solution (ht : ∀ c ∈ branch F i b, t ∩ c.vars ≠ c.neg) :
    ∀ c ∈ F, fixBit i b t ∩ c.vars ≠ c.neg := by
  intro c hc he
  obtain ⟨hs, h⟩ := (falsified c i b t).mp he
  exact ht _ (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hs⟩, rfl⟩) h

private noncomputable def indicator (K : Type u) [Field K] (i : σ) (b : Bool) : Cube σ K :=
  if b then bit K i else 1 - bit K i

private theorem indicator_slice (f : Cube σ K) (i : σ) (b : Bool) :
    indicator K i b * slice i b f = indicator K i b * f := by
  funext t
  cases b <;> by_cases h : i ∈ t <;>
    simp [indicator, bit, h, slice_apply, fixBit, Finset.insert_eq_of_mem, Finset.erase_eq_of_notMem]

/-- After lifting the erased clause, both the literal and its multiplier
    fit in the old support with at most one extra variable. -/
private theorem lift_branch (hf : f ∈ W K ↑(branch F i b) a) :
    indicator K i b * f ∈ W K ↑F (a+1) := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨c, hc, A, hd, rfl⟩ := h
    obtain ⟨c, hfilter, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hc, hs⟩ := Finset.mem_filter.mp hfilter
    have he : ml σ K (poly K (dropVar i c)) = slice i b (ml σ K (poly K c)) := by
      funext t
      simp [slice_apply, poly_apply, falsified, hs]
    rw [he, mul_left_comm, indicator_slice, mul_left_comm]
    have hsub : insert i A ∪ c.vars ⊆ insert i (A ∪ (dropVar i c).vars) := by
      simp only [Finset.subset_iff, Finset.mem_insert, Finset.mem_union, dropVar, Finset.mem_erase]
      grind
    have hcard := (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hd))
    have hx : bit K i * (mono K A * ml σ K (poly K c)) ∈ W K ↑F (a+1) := by
      rw [← mul_assoc, bit_mono]
      exact W_row hc hcard
    unfold indicator
    split
    · exact hx
    · rw [sub_mul, one_mul]
      apply Submodule.sub_mem _ _ hx
      apply W_row hc
      exact (Finset.card_le_card (Finset.union_subset_union
        (Finset.subset_insert i A) (Finset.Subset.refl c.vars))).trans hcard
  | zero => simp
  | add _ _ _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

private theorem split_indicator (f : Cube σ K) (i : σ) (b : Bool) :
    indicator K i b * f + indicator K i (!b) * f = f := by
  rw [← add_mul]
  cases b <;> simp [indicator]

private theorem slice_diff (i : σ) (b : Bool) (hf : f ∈ sqSpan (ml σ K) (a+1)) :
    slice i (!b) f - slice i b f ∈ sqSpan (ml σ K) a := by
  have h : slice i true f - slice i false f = diff i f := by
    funext t
    simp [slice_apply, fixBit, diff]
  cases b
  · exact h.symm ▸ diff_deg i hf
  · rw [← neg_sub, Bool.not_true, h]
    exact Submodule.neg_mem _ (diff_deg i hf)

private theorem empty_clause {c : Clause σ} (hc : c ∈ F) (he : c.vars = ∅)
    (hf : f ∈ sqSpan (ml σ K) (a+1)) {n : ℕ} (ha : a ≤ n) :
    f ∈ W K ↑F n := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s, hs, rfl⟩ := h
    have hd : (s ∪ c.vars).card ≤ n := by simpa [he] using (Nat.le_of_lt_succ hs).trans ha
    simpa [mono, poly, he] using W_row (K := K) (F := ↑F) hc hd
  | zero => simp
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => exact Submodule.smul_mem _ _ hx

private theorem lift_budget (n : ℕ) (F : Finset (Clause σ)) (hn : a + F.card ≤ n)
    (hf : f ∈ sqSpan (ml σ K) (a+1))
    (hv : ∀ t : Finset σ, (∀ c ∈ F, t ∩ c.vars ≠ c.neg) → f t = 0) :
    f ∈ W K ↑F n := by
  induction n generalizing a f F with
  | zero =>
    have he : F = ∅ := Finset.card_eq_zero.mp (by omega)
    have hz : f = 0 := funext fun t => hv t (by simp [he])
    rw [hz]
    exact Submodule.zero_mem _
  | succ n ih =>
    by_cases hF : F.Nonempty
    case neg =>
      have hz : f = 0 := funext fun t => hv t (fun c hc => (hF ⟨c, hc⟩).elim)
      rw [hz]
      exact Submodule.zero_mem _
    obtain ⟨c, hc⟩ := hF
    by_cases hvar : c.vars.Nonempty
    case neg => exact empty_clause hc (Finset.not_nonempty_iff_eq_empty.mp hvar) hf (by omega)
    obtain ⟨i, hi⟩ := hvar
    let b := decide (i ∉ c.neg)
    have hcut : (branch F i b).card < F.card := by
      apply branch_lt hc
      intro h
      simpa [b] using h hi
    have vanish (u : Bool) (t : Finset σ) (ht : ∀ c ∈ branch F i u, t ∩ c.vars ≠ c.neg) :
        slice i u f t = 0 := by
      rw [slice_apply]
      exact hv _ (fix_solution ht)
    have lower (u : Bool) (hu : (branch F i u).card < F.card) :
        slice i u f ∈ W K ↑(branch F i u) n :=
      ih _ (by omega) (slice_deg _ _ hf) (vanish u)
    have hgood := lower b hcut
    by_cases hm : ∃ d ∈ F, ¬ survives i (!b) d
    · -- Mixed variable. Both restrictions remove a clause.
      obtain ⟨d, hd, hbad⟩ := hm
      have h₁ := lift_branch hgood
      have h₂ := lift_branch (lower (!b) (branch_lt hd hbad))
      rw [indicator_slice] at h₁ h₂
      rw [← split_indicator f i b]
      exact Submodule.add_mem _ h₁ h₂
    · -- Pure variable. Every surviving clause on the good side omits i.
      push Not at hm
      have sub : (↑(branch F i b) : Set (Clause σ)) ⊆ ↑F := by
        intro d hd
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hF, hs⟩ := Finset.mem_filter.mp he
        have hne : i ∉ e.vars := by
          intro hi
          have heq := (hs hi).trans (hm e hF hi).symm
          cases hb : b <;> simp [hb] at heq
        have hneg : i ∉ e.neg := fun h => hne (e.sub h)
        have heq : dropVar i e = e := by
          simp [dropVar, Finset.erase_eq_of_notMem hne, Finset.erase_eq_of_notMem hneg]
        rw [heq]
        exact hF
      have sub' : branch F i b ⊆ branch F i (!b) := by
        intro d hd
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
        have hF := (Finset.mem_filter.mp he).1
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨hF, hm e hF⟩, rfl⟩
      have hdiff : slice i (!b) f - slice i b f ∈ W K ↑(branch F i (!b)) n := by
        have hd := slice_diff i b hf
        cases a with
        | zero =>
          have hz : slice i (!b) f - slice i b f = 0 := by simpa [sqSpan] using hd
          rw [hz]
          exact Submodule.zero_mem _
        | succ a =>
          have hle := branch_le F i (!b)
          apply ih _ (by omega) hd
          intro t ht
          rw [Pi.sub_apply, vanish _ _ ht, vanish b t (fun d hd => ht d (sub' hd)), sub_zero]
      have hsum := Submodule.add_mem _ (W_mono (Nat.le_succ n) (W_subset sub hgood))
        (lift_branch hdiff)
      rw [mul_sub, ← add_sub_assoc, add_comm, add_sub_assoc,
        ← eq_sub_of_add_eq (split_indicator (slice i b f) i b), indicator_slice,
        indicator_slice, add_comm, split_indicator] at hsum
      exact hsum

/-- A degree-at-most-a function vanishing on every solution has a static
    representation with support bound a plus the number of clauses. -/
theorem semantic_lifting (F : Finset (Clause σ)) (hf : f ∈ sqSpan (ml σ K) (a+1))
    (hv : ∀ t : Finset σ, (∀ c ∈ F, t ∩ c.vars ≠ c.neg) → f t = 0) :
    f ∈ W K ↑F (a + F.card) :=
  lift_budget _ F le_rfl hf hv

end ProofComplexity
