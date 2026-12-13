module

public import ProofComplexity.Clauses
public import ProofComplexity.Quotient

/-! Static clause multiples and the conditional degree transfer of round 14. -/

@[expose] public section

namespace ProofComplexity
open MvPolynomial

universe u
variable {σ : Type} [DecidableEq σ] {K : Type u} [Field K]
variable {F G : Set (Clause σ)} {d e : ℕ} {p : Cube σ K}

/-- The support bound counts the union even when a multiplier overlaps the clause. -/
noncomputable def W (K : Type u) [Field K] (F : Set (Clause σ)) (d : ℕ) :
    Submodule K (Cube σ K) :=
  Submodule.span K {p | ∃ c ∈ F, ∃ A : Finset σ,
    (A ∪ c.vars).card ≤ d ∧ p = mono K A * ml σ K (poly K c)}

theorem W_row {c : Clause σ} (hc : c ∈ F) {A : Finset σ} (hd : (A ∪ c.vars).card ≤ d) :
    mono K A * ml σ K (poly K c) ∈ W K F d :=
  Submodule.subset_span ⟨c, hc, A, hd, rfl⟩

theorem W_mono (h : d ≤ e) : W K F d ≤ W K F e := by
  apply Submodule.span_le.mpr
  rintro _ ⟨c, hc, A, hd, rfl⟩
  exact W_row hc (hd.trans h)

theorem W_subset (h : F ⊆ G) : W K F d ≤ W K G d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨c, hc, A, hd, rfl⟩
  exact W_row (h hc) hd

theorem W_bit (i : σ) (hp : p ∈ W K F d) : bit K i * p ∈ W K F (d+1) := by
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨c, hc, A, hd, rfl⟩ := h
    rw [← mul_assoc, bit_mono]
    apply W_row hc
    rw [Finset.insert_union]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hd)
  | zero => simp
  | add _ _ _ _ hx hy =>
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  | smul a _ _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ a hx

/-- On a falsifying assignment the overlapping variables in the multiplier
    must be negative literals. If so their factors are redundant. -/
theorem mono_mul_poly (K : Type u) [Field K] (A : Finset σ) (c : Clause σ) :
    mono K A * ml σ K (poly K c) =
      if A ∩ c.vars ⊆ c.neg then mono K (A \ c.vars) * ml σ K (poly K c) else 0 := by
  funext t
  by_cases ht : t ∩ c.vars = c.neg
  · have he : A ⊆ t ↔ A ∩ c.vars ⊆ c.neg ∧ A \ c.vars ⊆ t := by
      rw [← ht]
      constructor
      · intro h
        exact ⟨Finset.inter_subset_inter h (Finset.Subset.refl _),
          fun _ hi => h (Finset.mem_sdiff.mp hi).1⟩
      · rintro ⟨hin, hout⟩ i hi
        by_cases hv : i ∈ c.vars
        · exact (Finset.mem_inter.mp (hin (Finset.mem_inter.mpr ⟨hi, hv⟩))).1
        · exact hout (Finset.mem_sdiff.mpr ⟨hi, hv⟩)
    by_cases ha : A ∩ c.vars ⊆ c.neg <;> simp [mono_apply, poly_apply, ht, he, ha]
  · split <;> simp [poly_apply, ht]

variable [Fintype σ]

/-- Any nonzero static row combination has a derivable squarefree representative
    within its support cap. No zero axiom is needed for the empty span. -/
theorem W_to_PC (hp : p ∈ W K F d) (hn : p ≠ 0) : PC (inputs K F) d (rep σ K p) := by
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨c, hc, A, hd, rfl⟩ := h
    rw [mono_mul_poly] at hn ⊢
    split at hn
    next ha =>
      rw [ite_eq_left ha]
      have hdeg := poly_degree K c
      rw [← Finset.card_sdiff_add_card] at hd
      have hc' : PC (inputs K F) d (poly K c) := PC.input ⟨c, hc, rfl⟩ (by omega)
      have hprod := (hc'.prod_mul (A \ c.vars) (by omega)).multilinearize
      simpa only [map_mul, map_prod, ml_X, mono] using hprod
    next => exact (hn rfl).elim
  | zero => exact (hn rfl).elim
  | add x y _ _ hx hy =>
    by_cases h : x = 0
    · rw [h, zero_add] at hn ⊢
      exact hy hn
    by_cases h' : y = 0
    · rw [h', add_zero] at hn ⊢
      exact hx hn
    rw [map_add]
    exact (hx h).add (hy h')
  | smul a x _ hx =>
    rw [map_smul]
    exact (hx (fun h => hn (by rw [h, smul_zero]))).smul a

theorem one_mem_W_to_PC (h : (1 : Cube σ K) ∈ W K F d) : PC (inputs K F) d 1 := by
  have h1 : rep σ K 1 = 1 := by simpa [mono] using rep_mono (K := K) (∅ : Finset σ)
  rw [← h1]
  exact W_to_PC h one_ne_zero

/-- Conditional transfer from the global descent inclusions of round 14.
    The strict filtration at j-r means degree at most j-r-1. -/
theorem static_transfer {b D r : ℕ} (hr : r ≤ b) (hb : b < D+r)
    (hw : ∀ c ∈ F, c.vars.card ≤ D+r)
    (hdesc : ∀ j, b < j → j ≤ D+r → W K F j ⊓ sqSpan (ml σ K) (j-r) ≤ W K F (j-1))
    (hlow : ¬ PC (inputs K F) b 1) : ¬ PC (inputs K F) D 1 := by
  intro hp
  have htop : (1 : Cube σ K) ∈ W K F (D+r) := by
    rw [← map_one (ml σ K)]
    apply hp.mem_of_mul_closed (ml σ K) (by simp)
    · rintro _ ⟨c, hc, rfl⟩ _
      simpa [mono] using W_row (K := K) (A := ∅) (d := D+r) hc (by simpa using hw c hc)
    · intro i z hz hdeg
      have h := hdesc (D+r) hb le_rfl
      rw [Nat.add_sub_cancel] at h
      rw [ml_X]
      exact W_mono (by omega) (W_bit i (h ⟨hz, hdeg⟩))
  apply hlow
  apply one_mem_W_to_PC
  refine Nat.decreasingInduction' (motive := fun j => (1 : Cube σ K) ∈ W K F j) ?_ hb.le htop
  intro k hk hbk h
  have h1 : (1 : Cube σ K) ∈ sqSpan (ml σ K) (k+1-r) :=
    Submodule.subset_span ⟨∅, by simp; omega, by simp⟩
  exact hdesc (k+1) (by omega) hk ⟨h, h1⟩

end ProofComplexity
