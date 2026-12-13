module

public import ProofComplexity.Cube
public import ProofComplexity.PC

@[expose] public section

namespace ProofComplexity

universe u

variable {σ : Type} [Fintype σ]

/-- One block per degree, with a fixed enumeration breaking ties. -/
noncomputable def monRank (s : Finset σ) : ℕ :=
  s.card * Fintype.card (Finset σ) + (Fintype.equivFin (Finset σ) s).val

theorem monRank_injective : Function.Injective (monRank (σ := σ)) := by
  intro s t h
  have hmod (a : Finset σ) : monRank a % Fintype.card (Finset σ) =
      (Fintype.equivFin (Finset σ) a).val := by
    rw [monRank, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Fin.isLt _)]
  apply (Fintype.equivFin (Finset σ)).injective
  apply Fin.val_injective
  rw [← hmod, ← hmod, h]

theorem monRank_lt_degree (s : Finset σ) (d : ℕ) :
    monRank s < d * Fintype.card (Finset σ) ↔ s.card < d := by
  constructor
  · intro h
    by_contra! he
    exact h.not_ge ((Nat.mul_le_mul_right _ he).trans (Nat.le_add_right _ _))
  · intro h
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h))
    rw [monRank, Nat.succ_mul]
    exact Nat.add_lt_add_left (Fin.isLt _) _

variable (σ) [DecidableEq σ] (K : Type u) [Field K]

noncomputable def flag (n : ℕ) : Submodule K (Cube σ K) :=
  Submodule.span K (cubeBasis σ K '' {s | monRank s < n})

/-- At an unused rank this sum is empty. -/
noncomputable def coef (n : ℕ) : Cube σ K →ₗ[K] K :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset σ => monRank s = n), (cubeBasis σ K).coord s

theorem flag_mono : Monotone (flag σ K) := by
  intro i j hij
  exact Submodule.span_mono (Set.image_mono (fun _ hs => lt_of_lt_of_le hs hij))

theorem flag_zero : flag σ K 0 = ⊥ := by simp [flag]

theorem flag_deg (d : ℕ) :
    flag σ K (d * Fintype.card (Finset σ)) = sqSpan (ml σ K) d := by
  unfold flag sqSpan
  congr 1
  ext m
  simp only [Set.mem_image, Set.mem_ofPred_eq, monRank_lt_degree, cubeBasis_apply,
    mono, ml_X, eq_comm]

variable {σ} {K}

theorem mem_flag {n : ℕ} {q : Cube σ K} :
    q ∈ flag σ K n ↔ ∀ s, n ≤ monRank s → (cubeBasis σ K).repr q s = 0 := by
  rw [flag, Module.Basis.mem_span_image, Finsupp.support_subset_iff]
  simp

theorem flag_step (n : ℕ) {q : Cube σ K} (h : q ∈ flag σ K (n+1)) :
    q ∈ flag σ K n ↔ coef σ K n q = 0 := by
  rw [mem_flag, coef, LinearMap.sum_apply]
  constructor
  · intro hq
    exact Finset.sum_eq_zero fun s hs => hq s (Finset.mem_filter.mp hs).2.ge
  · intro hz s hs
    rcases hs.eq_or_lt with he | hl
    · rw [Finset.sum_eq_single_of_mem s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩)] at hz
      · exact hz
      · intro t ht hne
        exact (hne (monRank_injective ((Finset.mem_filter.mp ht).2.trans he))).elim
    · exact mem_flag.mp h s hl

end ProofComplexity
