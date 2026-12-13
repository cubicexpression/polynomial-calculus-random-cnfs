module
public import ProofComplexity.Cut

/-! Round 13 §5. Incidence saving after thinning the distant marks. -/
@[expose] public section
namespace ProofComplexity.Cut
open Finset Real
variable {n k b h l H : ℕ} {W x A : ℝ} {ω : Sample n k}
  {R : Finset (Mark (Row n k))} {V : Row n k → Finset (Fin n)}
  {U : ℕ → Finset (Fin n)} {T : Mark (Row n k) → Finset (Fin n)}
  {D : Mark (Row n k) → ℕ} {e : Row n k → ℕ}

theorem Valid.hits_le (v : Valid R V U T) (ω : Sample n k) :
    hitTotal V (tests R T) ω ≤ ∑ m ∈ R, (((ω m.2).1.val \ U m.1).card:ℝ) := by
  unfold hitTotal
  rw [← sum_fiberwise R Prod.snd]
  refine sum_le_sum fun i _ => ?_
  rw [tests, inter_biUnion, ← Nat.cast_sum]
  apply Nat.cast_le.mpr
  refine card_biUnion_le.trans (sum_le_sum fun m hm => ?_)
  obtain ⟨hm0, rfl⟩ := mem_filter.mp hm
  apply card_le_card
  intro j hj
  obtain ⟨hx, hT⟩ := mem_inter.mp hj
  exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1, disjoint_left.mp (v.outside m hm0) hT⟩

private theorem far_log {y : ℝ} (hx : 10000 ≤ x) (hy : x^10 ≤ y) :
    12*(200*log y) ≤ y := by
  have h2 : (4800:ℝ)^2 ≤ y :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : 4800 ≤ x) 2).trans
      ((pow_le_pow_right₀ (by linarith : 1 ≤ x) (by decide : 2 ≤ 10)).trans hy)
  have hy0 : 0 ≤ y := (sq_nonneg _).trans h2
  have hl := log_le_self (sqrt_nonneg y)
  rw [log_sqrt hy0] at hl
  have hs := (le_sqrt (by norm_num) hy0).mpr h2
  linarith only [hl, mul_le_mul_of_nonneg_right hs (sqrt_nonneg y), sq_sqrt hy0]

/-- A distant success at enough cuts forces the low-hit event for a fixed
    test. Shared rows use the mean for their union of disjoint tests. -/
theorem Valid.far_saving (v : Valid R V U T)
    (light : ∀ m ∈ R, 2*e m.2 ≤ k ∧ 2*(V m.2).card ≤ n)
    (hv : ∀ j, 0 < (V j).card) (hh : 0 < h) (hn : 0 < n) (hk : n ≤ h*k)
    (hH : (h:ℝ)*x^8 ≤ H) (size : ∀ m ∈ R, D m ≤ 3*(T m).card)
    (hD : ∀ m ∈ R, (h:ℝ)*x^10 ≤ D m) (kept : b*l*H ≤ 20 * ∑ m ∈ R, D m)
    (big : W ≤ (b:ℝ)*l*x^4) (hw : 0 < W) (ha : 0 < A) (hx : 100000*(A+1000) ≤ x)
    (hits : ∀ m ∈ R, (((ω m.2).1.val \ U m.1).card:ℝ) ≤ 200*log ((D m:ℝ)/h)) :
    hitTotal V (tests R T) ω - (1-exp (-1))*
      (∑ i, (↑(k-e i : ℕ):ℝ)*((tests R T i).card/((V i).card:ℝ))) ≤ -A*W*x-100*W := by
  let μ := ∑ i, (↑(k-e i : ℕ):ℝ)*((tests R T i).card/((V i).card:ℝ))
  have h0 : 10000 ≤ x := by linarith
  have hμ : (∑ m ∈ R, (D m:ℝ)) / h ≤ 3*μ := by
    have hs := sum_le_sum size
    rw [← mul_sum] at hs
    have hd : (∑ m ∈ R, (D m:ℝ)) ≤ 3*∑ m ∈ R, ((T m).card:ℝ) := by exact_mod_cast hs
    have hk' : (1:ℝ)/h ≤ (k:ℝ)/n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (k:ℝ)]
      exact_mod_cast hk
    refine (div_le_div_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) h)).trans ?_
    rw [mul_div_assoc, div_eq_mul_inv, mul_comm _ (h:ℝ)⁻¹, ← one_div]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hk'
      (show 0 ≤ ∑ m ∈ R, ((T m).card:ℝ) by positivity)).trans (v.mean hn hv light))
      (by norm_num)
  have hu : 4*hitTotal V (tests R T) ω ≤ μ := by
    have h (m) (hm : m ∈ R) :
        12*(((ω m.2).1.val \ U m.1).card:ℝ) ≤ (D m:ℝ)*((h:ℝ)⁻¹) := by
      rw [← div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left (hits m hm) (by norm_num : (0:ℝ) ≤ 12)).trans
        (far_log h0 ((le_div_iff₀ (by positivity : (0:ℝ) < h)).mpr
          (by rw [mul_comm]; exact hD m hm)))
    have ht := sum_le_sum h
    rw [← mul_sum, ← sum_mul, ← div_eq_mul_inv] at ht
    linarith only [v.hits_le ω, ht, hμ]
  have hl : W*x^4 ≤ 60*μ := by
    have ht : (b:ℝ)*l*H ≤ 20*∑ m ∈ R, (D m:ℝ) := by exact_mod_cast kept
    rw [div_le_iff₀ (by positivity : (0:ℝ) < h)] at hμ
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < h)
    linarith only [mul_le_mul_of_nonneg_right big (show 0 ≤ x^4*h by positivity),
      mul_le_mul_of_nonneg_left hH (show 0 ≤ (b:ℝ)*l by positivity), ht, hμ]
  have hμ0 : 0 ≤ μ := by unfold μ; positivity
  have he : 1/2 ≤ 1-exp (-1) := by
    rw [exp_neg]
    have hinv := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
    rw [one_div (exp 1)] at hinv
    linarith
  have hs : 240*(A*x+100) ≤ x^4 := by
    nlinarith only [h0, mul_le_mul_of_nonneg_right hx (show 0 ≤ x by linarith),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h0 2) (sq_nonneg x)]
  linarith only [hl, hu, mul_le_mul_of_nonneg_right he hμ0, mul_le_mul_of_nonneg_left hs hw.le]

end ProofComplexity.Cut
