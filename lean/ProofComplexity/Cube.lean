module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace ProofComplexity

universe u

/-- An assignment is the set of variables assigned true. -/
abbrev Cube (σ : Type) (K : Type u) := Finset σ → K

variable {σ : Type} [DecidableEq σ] {K : Type u} [Field K]

noncomputable def bit (K : Type u) [Field K] (i : σ) : Cube σ K :=
  fun s => if i ∈ s then 1 else 0

noncomputable def mono (K : Type u) [Field K] (s : Finset σ) : Cube σ K :=
  ∏ i ∈ s, bit K i

theorem mono_apply (K : Type u) [Field K] (s t : Finset σ) :
    mono K s t = if s ⊆ t then 1 else 0 := by
  rw [mono, Finset.prod_apply]
  split
  next h => exact Finset.prod_eq_one fun i hi => ite_eq_left (h hi)
  next h =>
    obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hi (ite_eq_right hit)

theorem mono_independent (σ : Type) [Fintype σ] [DecidableEq σ] (K : Type u) [Field K] :
    LinearIndependent K (mono K : Finset σ → Cube σ K) := by
  classical
  rw [linearIndependent_iff']
  intro S c h t ht
  by_contra hct
  -- Evaluate at a smallest support with nonzero coefficient.
  have hne : (S.filter fun s => c s ≠ 0).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, hct⟩⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  obtain ⟨hsS, hcs⟩ := Finset.mem_filter.mp hs
  have he := congrFun h s
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem s hsS] at he
  · exact hcs (by simpa [mono_apply] using he)
  · intro a ha hne
    by_cases hca : c a = 0
    · simp [hca]
    have hn : ¬ a ⊆ s := fun has =>
      hne (Finset.eq_of_subset_of_card_le has (hmin a (Finset.mem_filter.mpr ⟨ha, hca⟩)))
    simp [mono_apply, hn]

theorem mono_span (σ : Type) [Fintype σ] [DecidableEq σ] (K : Type u) [Field K] :
    Submodule.span K (Set.range (mono K : Finset σ → Cube σ K)) = ⊤ :=
  (mono_independent σ K).span_eq_top_of_card_eq_finrank (Module.finrank_pi K).symm

noncomputable def cubeBasis (σ : Type) [Fintype σ] [DecidableEq σ] (K : Type u) [Field K] :
    Module.Basis (Finset σ) K (Cube σ K) :=
  Module.Basis.mk (mono_independent σ K) (mono_span σ K).ge

@[simp] theorem cubeBasis_apply [Fintype σ] (s : Finset σ) :
    cubeBasis σ K s = mono K s :=
  Module.Basis.mk_apply _ _ s

/-- Evaluation of ordinary polynomials on all Boolean assignments. -/
noncomputable def ml (σ : Type) [DecidableEq σ] (K : Type u) [Field K] :
    MvPolynomial σ K →ₐ[K] Cube σ K :=
  MvPolynomial.aeval (bit K)

@[simp] theorem ml_X (i : σ) : ml σ K (MvPolynomial.X i) = bit K i :=
  MvPolynomial.aeval_X _ _

@[simp] theorem bit_sq (i : σ) : bit K i ^ 2 = bit K i := by
  funext s
  by_cases h : i ∈ s <;> simp [bit, h]

end ProofComplexity
