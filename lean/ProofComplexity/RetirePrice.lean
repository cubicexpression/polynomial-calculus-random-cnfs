module

public import ProofComplexity.Moment

/-! Finite prices for sparse retirement and endpoint lists, Round 13 §6. -/

@[expose] public section
namespace ProofComplexity
open Finset Real
variable {ι : Type} {A : Finset ι} {F : Finset (Finset ι)} {W x y q : ℝ}

/-- The whole lower tail is counted, including the empty list. Weighting each
    set by the reciprocal of y to its size avoids encoding the size separately. -/
theorem subset_price (hy : 1 ≤ y) (hs : F ⊆ A.powerset)
    (hq : ∀ S ∈ F, (S.card : ℝ) ≤ q) :
    (F.card : ℝ) ≤ exp (q * log y + A.card / y) := by
  have hy' : 0 < y := by linarith
  calc
    (F.card : ℝ) = ∑ _S ∈ F, (1 : ℝ) := by simp
    _ ≤ ∑ S ∈ F, exp (q * log y) * ∏ _i ∈ S, y⁻¹ := by
      refine sum_le_sum fun S hS => ?_
      rw [prod_const, inv_pow, ← exp_log hy', ← exp_nat_mul, ← exp_neg, ← exp_add, exp_log hy']
      apply one_le_exp
      linarith [mul_le_mul_of_nonneg_right (hq S hS) (log_nonneg hy)]
    _ ≤ exp (q * log y) * ∑ S ∈ A.powerset, ∏ _i ∈ S, y⁻¹ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => prod_nonneg fun _ _ => by positivity))
        (exp_pos _).le
    _ ≤ exp (q * log y + A.card / y) := by
      rw [← prod_add_one, prod_const, exp_add, div_eq_mul_inv, exp_nat_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _) (exp_pos _).le

/-- Choose a cover of at most 4l endpoints from a known pool. The parameter
    y may be any upper bound on the pool size divided by l that is at least 1. -/
theorem cover_price {l : ℕ} (hy : 1 ≤ y) (ha : (A.card : ℝ) ≤ y * l)
    (hs : F ⊆ A.powerset) (hq : ∀ S ∈ F, S.card ≤ 4*l) :
    (F.card : ℝ) ≤ exp (l * (1 + 4 * log y)) := by
  refine (subset_price (q := 4*l) hy hs (fun S h => by exact_mod_cast hq S h)).trans
    (exp_le_exp.mpr ?_)
  have : (A.card : ℝ) / y ≤ l := (div_le_iff₀ (by linarith : 0 < y)).mpr
    (ha.trans_eq (mul_comm _ _))
  linarith

/-- A tangent bound, valid for any selected rows, including a restarted run. -/
theorem exception_sum_le (e : ι → ℕ) (S : Finset ι) (hy : 0 < y) :
    (∑ i ∈ S, (e i : ℝ)) ≤ 7 * (S.card * log y + (∑ i ∈ S, (7/6 : ℝ)^(e i)) / y) := by
  have hlo : 1/7 ≤ log (7/6:ℝ) := by
    have hl := log_le_sub_one_of_pos (show (0:ℝ) < (7/6)⁻¹ by norm_num)
    rw [log_inv] at hl
    linarith
  have h (i : ι) : (e i : ℝ) ≤ 7 * (log y + (7/6:ℝ)^(e i) * y⁻¹) := by
    have ht := log_le_sub_one_of_pos (show (0:ℝ) < (7/6)^(e i) / y by positivity)
    rw [log_div (by positivity) hy.ne', log_pow, div_eq_mul_inv _ y] at ht
    linarith [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) (e i))]
  have hs := sum_le_sum (s := S) (fun i _ => h i)
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← div_eq_mul_inv] at hs
  exact hs

private theorem scale_log (hx : 10 ≤ x) : 1 ≤ log x := by
  have hl := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at hl
  have he := log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ x by linarith)
  rw [log_pow] at he
  norm_num at he hl
  linarith

/-- The cost of identifying the newly retired subset of at most W rows. -/
theorem retirement_price (hx : 10 ≤ x) (ha : (A.card : ℝ) ≤ W) (hs : F ⊆ A.powerset)
    (hq : ∀ S ∈ F, (S.card : ℝ) ≤ 20*W/x^2) :
    (F.card : ℝ) ≤ exp (41 * W * log x / x^2) := by
  have hl := scale_log hx
  have hw := (Nat.cast_nonneg (α := ℝ) A.card).trans ha
  refine (subset_price (y := x^2) (one_le_pow₀ (by linarith : 1 ≤ x)) hs hq).trans
    (exp_le_exp.mpr ?_)
  rw [log_pow]
  push_cast
  have hx' : 0 < x := by linarith
  field_simp
  linarith [mul_le_mul_of_nonneg_left hl hw]

/-- The number of exceptional literals in the retired subset, for a total
    exponential budget of at most 200L and L ≤ 1.1W. -/
theorem retirement_exceptions (e : ι → ℕ) {S : Finset ι} (hx : 10 ≤ x)
    (hs : S ⊆ A) (hq : (S.card : ℝ) ≤ 20*W/x^2)
    (ha : (∑ i ∈ A, (7/6 : ℝ)^(e i)) ≤ 220*W) :
    (∑ i ∈ S, (e i : ℝ)) ≤ 1820 * W * log x / x^2 := by
  have hx' : 0 < x := by linarith
  have hl := scale_log hx
  have hw : 0 ≤ W := by
    have h := (sum_nonneg (s := A) (fun i _ => by positivity : ∀ i ∈ A, 0 ≤ (7/6:ℝ)^(e i))).trans ha
    linarith
  have hm := (sum_le_sum_of_subset_of_nonneg hs
    (f := fun i => (7/6:ℝ)^(e i)) (fun _ _ _ => by positivity)).trans ha
  refine (exception_sum_le e S (by positivity : 0 < x^2)).trans ?_
  rw [log_pow]
  push_cast
  field_simp at hq ⊢
  linarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ log x by linarith),
    mul_le_mul_of_nonneg_left hl hw]

end ProofComplexity
