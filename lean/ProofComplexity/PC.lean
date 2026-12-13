module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.LinearAlgebra.Span.Basic

/-! Ordinary polynomial calculus and the transfer in Conneryd §2.2. -/

@[expose] public section

namespace ProofComplexity
open MvPolynomial

universe u
variable {σ : Type} {K : Type u} [Field K]

/-- Derivability at peak total degree at most `D`. Each premise may be reused.
    Only the polynomial after cancellation is tested on the resulting line. -/
inductive PC (P : Set (MvPolynomial σ K)) (D : ℕ) : MvPolynomial σ K → Prop
  | input {p} (hp : p ∈ P) (deg : p.totalDegree ≤ D) : PC P D p
  | boolean (i : σ) (deg : ((X i : MvPolynomial σ K) ^ 2 - X i).totalDegree ≤ D) :
      PC P D (X i ^ 2 - X i)
  | linear {p q} (a b : K) (hp : PC P D p) (hq : PC P D q)
      (deg : (a • p + b • q).totalDegree ≤ D) : PC P D (a • p + b • q)
  | mul {p} (i : σ) (hp : PC P D p) (deg : (X i * p).totalDegree ≤ D) : PC P D (X i * p)

variable {B : Type u} [CommRing B] [Algebra K B]
variable {P : Set (MvPolynomial σ K)} {D : ℕ} {p : MvPolynomial σ K}

theorem PC.degree (hp : PC P D p) : p.totalDegree ≤ D := by
  cases hp <;> assumption

theorem PC.add {q : MvPolynomial σ K} (hp : PC P D p) (hq : PC P D q) : PC P D (p + q) := by
  have hd := (totalDegree_add p q).trans (max_le hp.degree hq.degree)
  simpa only [one_smul] using PC.linear 1 1 hp hq (by simpa only [one_smul] using hd)

theorem PC.smul (hp : PC P D p) (a : K) : PC P D (a • p) := by
  have hd := (totalDegree_smul_le a p).trans hp.degree
  simpa only [zero_smul, add_zero] using
    PC.linear a 0 hp hp (by simpa only [zero_smul, add_zero] using hd)

/-- Multiply an existing line one variable at a time within the same cap. -/
theorem PC.prod_mul (hp : PC P D p) (S : Finset σ) (hd : S.card + p.totalDegree ≤ D) :
    PC P D ((∏ i ∈ S, X i) * p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa
  | insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hd
    rw [Finset.prod_insert hi, mul_assoc]
    apply PC.mul i (ih (by omega))
    have hs : (∏ j ∈ S, (X j : MvPolynomial σ K)).totalDegree ≤ S.card := by
      simpa using totalDegree_finsetProd S (fun j => (X j : MvPolynomial σ K))
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_X]
    have := (totalDegree_mul _ p).trans (Nat.add_le_add_right hs p.totalDegree)
    omega

/-- Strict filtration at `D` in a Boolean representation. -/
def sqSpan (π : MvPolynomial σ K →ₐ[K] B) (D : ℕ) : Submodule K B :=
  Submodule.span K {m | ∃ S : Finset σ, S.card < D ∧ m = ∏ j ∈ S, π (X j)}

/-- Collapsing repeated variables does not increase degree. -/
theorem mem_sqSpan (π : MvPolynomial σ K →ₐ[K] B) (hπ : ∀ i, π (X i) ^ 2 = π (X i))
    (hp : p.totalDegree < D) : π p ∈ sqSpan π D := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hcard : s.support.card ≤ s.sum (fun _ e => e) := by
    calc
      _ = ∑ _i ∈ s.support, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  rw [monomial_eq, C_mul', map_smul, Finsupp.prod, map_prod]
  apply Submodule.smul_mem
  refine Submodule.subset_span ⟨s.support, hcard.trans_lt ((le_totalDegree hs).trans_lt hp), ?_⟩
  refine Finset.prod_congr rfl fun i hi => ?_
  have hid : IsIdempotentElem (π (X i)) := by rw [IsIdempotentElem, ← sq, hπ]
  rw [map_pow, hid.pow_eq (Finsupp.mem_support_iff.mp hi)]

/-- A submodule need only be closed under multiplication on its part below `D`.
    The degree test is on ordinary polynomials, before passing to the quotient. -/
theorem PC.mem_of_mul_closed (hp : PC P D p) (π : MvPolynomial σ K →ₐ[K] B)
    (hπ : ∀ i, π (X i) ^ 2 = π (X i)) (W : Submodule K B)
    (hP : ∀ q ∈ P, q.totalDegree ≤ D → π q ∈ W)
    (hmul : ∀ i z, z ∈ W → z ∈ sqSpan π D → π (X i) * z ∈ W) : π p ∈ W := by
  induction hp with
  | input h deg => exact hP _ h deg
  | boolean i _ =>
    rw [map_sub, map_pow, hπ, sub_self]
    exact W.zero_mem
  | linear a b _ _ _ ih₁ ih₂ =>
    rw [map_add, map_smul, map_smul]
    exact W.add_mem (W.smul_mem a ih₁) (W.smul_mem b ih₂)
  | @mul q i _ deg ih =>
    by_cases hz : q = 0
    · rw [hz, mul_zero, map_zero]
      exact W.zero_mem
    rw [totalDegree_mul_of_isDomain (X_ne_zero i) hz, totalDegree_X, add_comm] at deg
    rw [map_mul]
    exact hmul _ _ ih (mem_sqSpan π hπ (Nat.lt_of_succ_le deg))

/-- A pseudo-reduction annihilates every line, even after cancellation. -/
theorem PC.annihilated (hp : PC P D p) (π : MvPolynomial σ K →ₐ[K] B)
    (hπ : ∀ i, π (X i) ^ 2 = π (X i)) (R : B →ₗ[K] B)
    (hP : ∀ q ∈ P, q.totalDegree ≤ D → R (π q) = 0)
    (hR : ∀ i (S : Finset σ), S.card < D →
      R (π (X i) * ∏ j ∈ S, π (X j)) = R (π (X i) * R (∏ j ∈ S, π (X j)))) :
    R (π p) = 0 := by
  refine hp.mem_of_mul_closed π hπ (LinearMap.ker R) hP ?_
  intro i z hz hs
  have heq : R (π (X i) * z) = R (π (X i) * R z) := by
    clear hz
    induction hs using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨S, hS, rfl⟩ := h
      exact hR i S hS
    | zero => simp
    | add _ _ _ _ hx hy => simp only [mul_add, map_add, hx, hy]
    | smul _ _ _ hx => simp only [mul_smul_comm, map_smul, hx]
  rw [LinearMap.mem_ker] at hz ⊢
  rw [heq, hz, mul_zero, map_zero]

/-- Conneryd Definition 2.3 implies the ordinary PC lower bound with no degree loss. -/
theorem PC.no_refutation [Nontrivial B] (π : MvPolynomial σ K →ₐ[K] B)
    (hπ : ∀ i, π (X i) ^ 2 = π (X i)) (R : B →ₗ[K] B) (h1 : R 1 = 1)
    (hP : ∀ q ∈ P, q.totalDegree ≤ D → R (π q) = 0)
    (hR : ∀ i (S : Finset σ), S.card < D →
      R (π (X i) * ∏ j ∈ S, π (X j)) = R (π (X i) * R (∏ j ∈ S, π (X j)))) :
    ¬ PC P D 1 := by
  intro hp
  have h := hp.annihilated π hπ R hP hR
  rw [map_one, h1] at h
  exact one_ne_zero h

end ProofComplexity
