module

public import ProofComplexity.Degree
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Maps

/-! Evaluation on the Boolean cube and degree-preserving PC multilinearization. -/

@[expose] public section

namespace ProofComplexity
open MvPolynomial

universe u
variable {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type u} [Field K]
variable {P : Set (MvPolynomial σ K)} {D : ℕ} {p : MvPolynomial σ K}

/-- The squarefree representative of a Boolean function. -/
noncomputable def rep (σ : Type) [Fintype σ] [DecidableEq σ] (K : Type u) [Field K] :
    Cube σ K →ₗ[K] MvPolynomial σ K :=
  (cubeBasis σ K).constr K (fun s => ∏ i ∈ s, X i)

@[simp] theorem rep_mono (s : Finset σ) : rep σ K (mono K s) = ∏ i ∈ s, X i := by
  rw [← cubeBasis_apply, rep, Module.Basis.constr_basis]

@[simp] theorem ml_rep (z : Cube σ K) : ml σ K (rep σ K z) = z := by
  have hz : z ∈ Submodule.span K (Set.range (mono K : Finset σ → Cube σ K)) := by
    rw [mono_span]
    exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s, rfl⟩ := h
    rw [rep_mono, map_prod]
    simp [mono]
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul _ _ _ hx => rw [map_smul, map_smul, hx]

theorem ml_surjective (σ : Type) [Fintype σ] [DecidableEq σ] (K : Type u) [Field K] :
    Function.Surjective (ml σ K) :=
  fun z => ⟨rep σ K z, ml_rep z⟩

theorem rep_ml_degree (p : MvPolynomial σ K) :
    (rep σ K (ml σ K p)).totalDegree ≤ p.totalDegree := by
  have hs := mem_sqSpan (ml σ K) (by simp) (Nat.lt_succ_self p.totalDegree)
  generalize ml σ K p = z at hs ⊢
  induction hs using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s, hs, rfl⟩ := h
    simp only [ml_X]
    rw [← mono, rep_mono]
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using Nat.le_of_lt_succ hs
  | zero => simp
  | add _ _ _ _ hx hy =>
    rw [map_add]
    exact (totalDegree_add _ _).trans (max_le hx hy)
  | smul _ _ _ hx =>
    rw [map_smul]
    exact (totalDegree_smul_le _ _).trans hx

/-- The only correction for multiplying a squarefree term by a repeated variable
    is a product of the corresponding Boolean axiom with the other variables. -/
private theorem pc_rep_mul (h0 : PC P D 0) (i : σ) {z : Cube σ K} (hz : z ∈ sqSpan (ml σ K) D) :
    PC P D (X i * rep σ K z - rep σ K (bit K i * z)) := by
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s, hs, rfl⟩ := h
    simp only [ml_X]
    rw [← mono, bit_mono, rep_mono, rep_mono]
    by_cases hi : i ∈ s
    · have hs' := Finset.card_erase_add_one hi
      have hd : ((X i : MvPolynomial σ K) ^ 2 - X i).totalDegree ≤ 2 :=
        (totalDegree_sub _ _).trans (by simp)
      have hb := PC.boolean (P := P) (D := D) i (hd.trans (by omega))
      have hprod := hb.prod_mul (s.erase i) (by omega)
      rw [Finset.insert_eq_of_mem hi, ← Finset.mul_prod_erase s X hi, ← mul_assoc, ← sq,
        ← sub_mul, mul_comm]
      exact hprod
    · rw [Finset.prod_insert hi, sub_self]
      exact h0
  | zero => simpa
  | add _ _ _ _ hx hy =>
    rw [map_add, mul_add, mul_add, map_add, add_sub_add_comm]
    exact hx.add hy
  | smul a _ _ hx =>
    rw [map_smul, mul_smul_comm, mul_smul_comm, map_smul, ← smul_sub]
    exact hx.smul a

/-- The hypothesis supplies the zero line even for caps below the degree of a
    Boolean axiom. Every nonempty derivation supplies it by scalar multiplication. -/
theorem pc_sub_rep (h0 : PC P D 0) (hd : p.totalDegree ≤ D) :
    PC P D (p - rep σ K (ml σ K p)) := by
  have hm : ∀ (s : σ →₀ ℕ) (a : K), (monomial s a).totalDegree ≤ D →
      PC P D (monomial s a - rep σ K (ml σ K (monomial s a))) := by
    apply induction_on_monomial (motive := fun q : MvPolynomial σ K =>
      q.totalDegree ≤ D → PC P D (q - rep σ K (ml σ K q)))
    · intro a _
      have hc : (C a : MvPolynomial σ K) = a • ∏ i ∈ (∅ : Finset σ), X i := by
        simp [smul_eq_C_mul]
      rw [hc, map_smul, map_prod, map_smul]
      simp only [ml_X]
      rw [← mono, rep_mono, sub_self]
      exact h0
    · intro q i ih hq
      by_cases h : q = 0
      · simpa [h]
      rw [totalDegree_mul_of_isDomain h (X_ne_zero i), totalDegree_X] at hq
      have he := (totalDegree_sub q _).trans (max_le le_rfl (rep_ml_degree q))
      have hx := PC.mul i (ih (by omega)) ((totalDegree_mul _ _).trans (by
        rw [totalDegree_X]
        omega))
      have hz := mem_sqSpan (ml σ K) (by simp) (Nat.lt_of_succ_le hq)
      have hc := hx.add (pc_rep_mul h0 i hz)
      rw [mul_sub, sub_add_sub_cancel, mul_comm (X i), ← ml_X, ← map_mul, mul_comm (X i)] at hc
      exact hc
  rw [p.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_induction _ (fun q => PC P D q) (fun _ _ => PC.add) h0
  intro s hs
  exact hm s _ ((totalDegree_monomial_le _ _).trans ((le_totalDegree hs).trans hd))

theorem PC.multilinearize (hp : PC P D p) : PC P D (rep σ K (ml σ K p)) := by
  have h0 : PC P D 0 := by simpa using hp.smul 0
  have h := hp.add ((pc_sub_rep h0 hp.degree).smul (-1))
  simpa [← sub_eq_add_neg] using h

/-- The Boolean axioms generate exactly the kernel of evaluation. -/
theorem ml_ker (σ : Type) [Fintype σ] [DecidableEq σ] (K : Type u) [Field K] :
    RingHom.ker (ml σ K) =
      Ideal.span (Set.range fun i : σ => (X i : MvPolynomial σ K) ^ 2 - X i) := by
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker] at hp
    have h0 : PC ({0} : Set (MvPolynomial σ K)) p.totalDegree 0 := PC.input rfl (by simp)
    have h := pc_sub_rep h0 (le_refl p.totalDegree)
    rw [hp, map_zero, sub_zero] at h
    generalize p.totalDegree = D at h
    clear hp h0
    induction h with
    | input h _ =>
      obtain rfl := Set.mem_singleton_iff.mp h
      exact Ideal.zero_mem _
    | boolean i _ => exact Ideal.subset_span ⟨i, rfl⟩
    | linear a b _ _ _ hx hy =>
      rw [smul_eq_C_mul, smul_eq_C_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ hy)
    | mul i _ _ hx => exact Ideal.mul_mem_left _ _ hx
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simp

end ProofComplexity
