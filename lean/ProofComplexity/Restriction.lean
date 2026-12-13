module

public import ProofComplexity.Clauses
public import ProofComplexity.Flag
public import ProofComplexity.Triangular

@[expose] public section

namespace ProofComplexity

universe u
variable {σ : Type} [DecidableEq σ] {K : Type u} [Field K]
  {A B S : Finset σ} {p : Cube σ K} {F E : Set (Clause σ)}

/-- Fix coordinates in A to their truth values in B, leaving all others free. -/
noncomputable def restrictCube (K : Type u) [Field K] (A B : Finset σ) :
    Cube σ K →ₐ[K] Cube σ K :=
  AlgHom.pi fun t => Pi.evalAlgHom K (fun _ => K) ((t \ A) ∪ (A ∩ B))

theorem restrict_apply (A B : Finset σ) (p : Cube σ K) (t : Finset σ) :
    restrictCube K A B p t = p ((t \ A) ∪ (A ∩ B)) := rfl

theorem restrict_mono (K : Type u) [Field K] (A B S : Finset σ) :
    restrictCube K A B (mono K S) = if S ∩ A ⊆ B then mono K (S \ A) else 0 := by
  funext t
  have h : S ⊆ (t \ A) ∪ (A ∩ B) ↔ S ∩ A ⊆ B ∧ S \ A ⊆ t := by
    simp only [Finset.subset_iff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    grind
  by_cases hs : S ∩ A ⊆ B <;> simp [restrict_apply, mono_apply, h, hs]

/-- Untouched generators survive. Each removed generator has a satisfied literal. -/
theorem restrict_J (hE : ∀ c ∈ E, Disjoint c.vars A)
    (hsat : ∀ c ∈ F \ E, ∃ i ∈ c.vars, i ∈ A ∧ ¬ (i ∈ B ↔ i ∈ c.neg))
    (hp : p ∈ J K F) : restrictCube K A B p ∈ J K E := by
  have h : Ideal.span ((ml σ K) '' inputs K F) ≤
      Ideal.comap (restrictCube K A B) (Ideal.span ((ml σ K) '' inputs K E)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    change restrictCube K A B (ml σ K (poly K c)) ∈ J K E
    by_cases he : c ∈ E
    · have heq : restrictCube K A B (ml σ K (poly K c)) = ml σ K (poly K c) := by
        funext t
        have ht : ((t \ A) ∪ (A ∩ B)) ∩ c.vars = t ∩ c.vars := by
          ext i
          by_cases hi : i ∈ c.vars
          · simp [hi, Finset.disjoint_left.mp (hE c he) hi]
          · simp [hi]
        rw [restrict_apply, poly_apply, ht, poly_apply]
      rw [heq]
      exact poly_mem he
    · obtain ⟨i, hi, ha, hn⟩ := hsat c ⟨hc, he⟩
      have hz : restrictCube K A B (ml σ K (poly K c)) = 0 := by
        funext t
        have ht : ((t \ A) ∪ (A ∩ B)) ∩ c.vars ≠ c.neg := by
          intro ht
          apply hn
          rw [← ht]
          simp [ha, hi]
        rw [restrict_apply, poly_apply, ite_eq_right ht]
        rfl
      rw [hz]
      exact (J K E).zero_mem
  exact h hp

variable [Fintype σ]

theorem restrict_flag (A B : Finset σ) {n : ℕ} (hp : p ∈ flag σ K n) :
    restrictCube K A B p ∈ flag σ K n := by
  unfold flag at hp
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨T, hT, rfl⟩ := h
    change monRank T < n at hT
    rw [cubeBasis_apply, restrict_mono]
    split
    · have hle : monRank (T \ A) ≤ monRank T := by
        by_cases he : T \ A = T
        · exact le_of_eq (congrArg monRank he)
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, he⟩)
        exact ((monRank_lt_degree _ _).mpr hlt).le.trans (Nat.le_add_right _ _)
      exact Submodule.subset_span ⟨T \ A, hle.trans_lt hT, cubeBasis_apply _⟩
    · exact (flag σ K n).zero_mem
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact (flag σ K n).add_mem hx hy
  | smul a _ _ hx => rw [map_smul]; exact (flag σ K n).smul_mem a hx

theorem restrict_coef (B : Finset σ) (hS : Disjoint S A)
    (hp : p ∈ flag σ K (monRank S + 1)) :
    coef σ K (monRank S) (restrictCube K A B p) = coef σ K (monRank S) p := by
  unfold flag at hp
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨T, hT, rfl⟩ := h
    rcases (Nat.le_of_lt_succ hT).eq_or_lt with he | hl
    · obtain rfl := monRank_injective he
      rw [cubeBasis_apply, restrict_mono, Finset.sdiff_eq_self_of_disjoint hS,
        Finset.disjoint_iff_inter_eq_empty.mp hS, ite_eq_left (Finset.empty_subset _)]
    · have hz {q : Cube σ K} (hq : q ∈ flag σ K (monRank S)) : coef σ K (monRank S) q = 0 :=
        (flag_step _ (flag_mono σ K (Nat.le_succ _) hq)).mp hq
      have hq : cubeBasis σ K T ∈ flag σ K (monRank S) := Submodule.subset_span ⟨T, hl, rfl⟩
      rw [hz (restrict_flag A B hq), hz hq]
  | zero => simp
  | add _ _ _ _ hx hy => simp only [map_add, hx, hy]
  | smul _ _ _ hx => simp only [map_smul, hx]

/-- An autarky avoiding S removes its clauses from a witness for the same monic pivot. -/
theorem restrict_pivot (hS : Disjoint S A) (hE : ∀ c ∈ E, Disjoint c.vars A)
    (hsat : ∀ c ∈ F \ E, ∃ i ∈ c.vars, i ∈ A ∧ ¬ (i ∈ B ↔ i ∈ c.neg))
    (hp : Pivot (flag σ K) (coef σ K) (J K) F (monRank S) p) :
    Pivot (flag σ K) (coef σ K) (J K) E (monRank S) (restrictCube K A B p) :=
  ⟨restrict_J hE hsat hp.1, restrict_flag A B hp.2.1, (restrict_coef B hS hp.2.1).trans hp.2.2⟩

end ProofComplexity
