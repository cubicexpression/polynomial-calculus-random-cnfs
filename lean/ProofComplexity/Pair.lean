module
public import ProofComplexity.Clauses
public import ProofComplexity.Degree
public import ProofComplexity.Flag
public import ProofComplexity.Triangular

@[expose] public section
namespace ProofComplexity
open Submodule
universe u
variable {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type u} [Field K]
  {G : Set (Set (Clause σ))} {F : Set (Clause σ)} {d : ℕ}

/-- A return is required only on pair unions, through the inclusive degree d. -/
def Contained (K : Type u) [Field K] (G : Set (Set (Clause σ))) (d : ℕ) : Prop :=
  Returns (flag σ K) (coef σ K) (J K) G ((d+1) * Fintype.card (Finset σ))

theorem pair_reduction (sat : ∀ A ∈ G, Sat A) (ret : Contained K G d) :
    ∃ R : Cube σ K →ₗ[K] Cube σ K, R 1 = 1 ∧
      (∀ A ∈ G, ∀ B ∈ G, ∀ p ∈ J K (A ∪ B), p ∈ sqSpan (ml σ K) (d+1) → R p = 0) ∧
      (∀ i p, p ∈ sqSpan (ml σ K) d → R (bit K i * p) = R (bit K i * R p)) ∧
      ∀ j p, p ∈ sqSpan (ml σ K) j → R p ∈ sqSpan (ml σ K) j := by
  obtain ⟨R, kill, corr⟩ := triangular (flag σ K) (coef σ K) (J K) G
    (flag_mono σ K) (flag_zero σ K) (fun n _ h => flag_step n h)
    (fun _ _ h => J_mono K h) _ ret
  rw [flag_deg] at kill
  have delta (m : ℕ) (p : Cube σ K) (hp : p ∈ sqSpan (ml σ K) m) :
      p - R p ∈ span K {q | q ∈ sqSpan (ml σ K) m ∧ ∃ A ∈ G, q ∈ J K A} := by
    specialize corr (m * Fintype.card (Finset σ))
    unfold Rows at corr
    rw [flag_deg] at corr
    exact corr p hp
  refine ⟨R, ?_, kill, ?_, ?_⟩
  · have h1 : (1 : Cube σ K) ∈ sqSpan (ml σ K) 1 :=
      subset_span ⟨∅, by simp, by simp⟩
    apply Eq.symm
    apply sub_eq_zero.mp
    have hd := delta 1 1 h1
    generalize (1 : Cube σ K) - R 1 = z at hd ⊢
    induction hd using span_induction with
    | mem q h =>
      obtain ⟨hq, A, hA, hJ⟩ := h
      obtain ⟨a, rfl⟩ := mem_span_singleton.mp (const_span hq)
      by_cases ha : a = 0
      · rw [ha, zero_smul]
      exact (sat_one K (sat A hA) (((J K A).smul_mem_iff ha).mp hJ)).elim
    | zero => rfl
    | add _ _ _ _ hx hy => rw [hx, hy, add_zero]
    | smul _ _ _ hx => rw [hx, smul_zero]
  · intro i p hp
    rw [← sub_eq_zero, ← map_sub, ← mul_sub]
    have hd := delta d p hp
    generalize p - R p = z at hd ⊢
    induction hd using span_induction with
    | mem q h =>
      obtain ⟨hq, A, hA, hJ⟩ := h
      exact kill A hA A hA _ (J_mul _ (J_mono K Set.subset_union_left hJ)) (bit_deg i hq)
    | zero => simp
    | add _ _ _ _ hx hy => rw [mul_add, map_add, hx, hy, add_zero]
    | smul _ _ _ hx => rw [mul_smul_comm, map_smul, hx, smul_zero]
  · intro m p hp
    have h : p - R p ∈ sqSpan (ml σ K) m :=
      by
        have hd := delta m p hp
        generalize p - R p = z at hd ⊢
        induction hd using span_induction with
        | mem _ h => exact h.1
        | zero => simp
        | add _ _ _ _ hx hy => exact add_mem hx hy
        | smul _ _ _ hx => exact Submodule.smul_mem _ _ hx
    simpa using (sqSpan (ml σ K) m).sub_mem hp h

/-- Round 2. This excludes ordinary refutations with all lines of degree ≤ d.
    Only the actually usable input axioms need to have degree ≤ d. -/
theorem contained_no_refutation (single : ∀ c ∈ F, {c} ∈ G)
    (sat : ∀ A ∈ G, Sat A) (ret : Contained K G d) : ¬ PC (inputs K F) d 1 := by
  obtain ⟨R, h1, kill, mul, _⟩ := pair_reduction sat ret
  refine PC.no_refutation (ml σ K) (by simp) R h1 ?_ ?_
  · rintro _ ⟨c, hc, rfl⟩ hdeg
    exact kill _ (single c hc) _ (single c hc) _
      (poly_mem (Or.inl (Set.mem_singleton _))) (mem_sqSpan _ (by simp) (Nat.lt_succ_of_le hdeg))
  · intro i s hs
    simp only [ml_X]
    exact mul i _ (mono_mem hs)

end ProofComplexity
