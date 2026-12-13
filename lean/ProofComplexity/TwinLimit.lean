module

public import ProofComplexity.Entropy

/-! Numerical bound for the two-part test of round 2. -/

@[expose] public section
namespace ProofComplexity
open Finset Filter Topology Real

noncomputable def twinCut (n k : ℕ) : ℝ :=
  (n : ℝ)/2 - (118/100:ℝ)*n / sqrt k

noncomputable def twinSize (n k : ℕ) : ℕ :=
  ⌊(59/100:ℝ)*n / sqrt k⌋₊

noncomputable def twinBound (n k d s : ℕ) : ℝ :=
  2^n * ((n.choose s : ℝ)^2 *
    (((n*2^k).choose s : ℝ) * (2 * (((d+s : ℕ) : ℝ)/n)^k)^s))

variable {n k d s : ℕ}

private theorem two_le_exp : (2 : ℝ) ≤ exp (694/1000) := by
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
  norm_num [sum_range_succ, Nat.factorial]

/-- The error from flooring the number of rows is at most one. -/
private theorem twin_parameters (hkn : 4*k ≤ n) (hz : 10000000000 ≤ sqrt k) :
    1 < twinSize n k ∧ twinSize n k ≤ n/4 ∧ k ≤ ⌊twinCut n k⌋₊ ∧
    ⌊twinCut n k⌋₊ + 2*twinSize n k ≤ n ∧
    (5899/10000:ℝ)*n ≤ twinSize n k * sqrt k ∧
    (⌊twinCut n k⌋₊ : ℝ) + twinSize n k ≤ (n:ℝ)/2 - (59/100:ℝ)*n / sqrt k := by
  have hz' : 0 < sqrt k := by linarith
  have hk : 4*(k : ℝ) ≤ n := by exact_mod_cast hkn
  have hsq := sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
  have hn : 10000 * sqrt k ≤ n := by nlinarith
  have hlow : (n : ℝ)/4 ≤ twinCut n k := by
    rw [twinCut, le_sub_comm, div_le_iff₀ hz']
    nlinarith [mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α := ℝ) n)]
  have ht := Nat.floor_le (show 0 ≤ twinCut n k by linarith)
  have hs : (twinSize n k : ℝ) ≤ (59/100:ℝ)*n / sqrt k := Nat.floor_le (by positivity)
  have hs' : (59/100:ℝ)*n / sqrt k < (twinSize n k : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hmain : (5899/10000:ℝ)*n ≤ twinSize n k * sqrt k := by
    linarith [(div_lt_iff₀ hz').mp hs']
  have hd := Nat.le_floor (show (k : ℝ) ≤ twinCut n k by linarith)
  change (⌊twinCut n k⌋₊ : ℝ) ≤ (n:ℝ)/2 - (118/100:ℝ)*n / sqrt k at ht
  rw [show (118/100:ℝ)*n / sqrt k = 2 * ((59/100:ℝ)*n / sqrt k) by ring] at ht
  refine ⟨?_, ?_, hd, ?_, hmain, ?_⟩
  · have h : (1:ℝ) < twinSize n k := by
      apply lt_of_mul_lt_mul_right _ hz'.le
      linarith
    exact_mod_cast h
  · have h : 4 * (twinSize n k : ℝ) ≤ n := by
      nlinarith [(le_div_iff₀ hz').mp hs,
        mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α := ℝ) (twinSize n k))]
    have : 4 * twinSize n k ≤ n := by exact_mod_cast h
    omega
  · have h : (⌊twinCut n k⌋₊ : ℝ) + 2 * (twinSize n k : ℝ) ≤ n := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast h
  · linarith

private theorem twin_exp_bound (hn : 0 < n) (hs : 1 < s) (hz : 10000000000 ≤ sqrt k)
    (hsize : (5899/10000:ℝ)*n ≤ s * sqrt k)
    (hcut : (d:ℝ) + s ≤ (n:ℝ)/2 - (59/100:ℝ)*n / sqrt k) :
    twinBound n k d s ≤ exp (-(1/1000:ℝ) * n) := by
  have hz' : 0 < sqrt k := by linarith
  have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let X := exp 1 * n / s
  let p := ((d:ℝ) + s) / n
  -- A quadratic Taylor term pays the three binomial overheads.
  have hx : X ≤ exp (sqrt k / 10000) := by
    have he : exp 1 ≤ 3 := by
      exact (exp_le_two_add_div_two_sub (x := 1) (by norm_num) (by norm_num)).trans_eq
        (by norm_num)
    calc
      X ≤ 6 * sqrt k := by
        unfold X
        rw [div_le_iff₀ hs']
        linarith [mul_le_mul_of_nonneg_right he hn'.le]
      _ ≤ (sqrt k / 10000)^2 / (2 : ℕ).factorial := by
        norm_num [Nat.factorial]
        nlinarith [mul_le_mul_of_nonneg_right hz hz'.le]
      _ ≤ _ := pow_div_factorial_le_exp _ (by positivity) _
  have h2 : (2:ℝ) ≤ exp (sqrt k / 10000) :=
    two_le_exp.trans (exp_le_exp.mpr (by linarith))
  have hp : 2*p ≤ exp (-(118/100:ℝ) / sqrt k) := by
    rw [neg_div]
    refine le_trans ?_ (one_sub_le_exp_neg _)
    unfold p
    rw [← mul_div_assoc, div_le_iff₀ hn']
    rw [sub_mul, one_mul, div_mul_eq_mul_div,
      show (118/100:ℝ)*n / sqrt k = 2 * ((59/100:ℝ)*n / sqrt k) by ring]
    linarith
  have he : X^3 * (2 * (2*p)^k) ≤ exp (-(11796/10000:ℝ) * sqrt k) := by
    have hxp : 0 ≤ X := by unfold X; positivity
    have hpp : 0 ≤ 2*p := by unfold p; positivity
    refine (mul_le_mul (pow_le_pow_left₀ hxp hx 3)
      (mul_le_mul h2 (pow_le_pow_left₀ hpp hp k) (by positivity) (by positivity))
        (by positivity) (by positivity)).trans_eq ?_
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
    congr 1
    have hsq := sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
    push_cast
    field_simp
    nlinarith
  have hbase : twinBound n k d s ≤ (2:ℝ)^n * (X^3 * (2 * (2*p)^k))^s := by
    unfold twinBound
    have hsp : 0 < s := by omega
    grw [choose_exp_le hsp, choose_exp_le hsp]
    push_cast
    rw [show exp 1 * ((n:ℝ) * 2^k) / s = X * 2^k by unfold X; ring]
    change _ * ((X^s)^2 * ((X * 2^k)^s * (2 * p^k)^s)) ≤ _
    rw [pow_right_comm X s 2, ← mul_pow, ← mul_pow, mul_pow 2 p]
    exact le_of_eq (by ring)
  have hxp : 0 ≤ X := by unfold X; positivity
  have hpp : 0 ≤ p := by unfold p; positivity
  refine hbase.trans ((mul_le_mul (pow_le_pow_left₀ (by norm_num) two_le_exp n)
    (pow_le_pow_left₀ (by positivity) he s) (by positivity) (by positivity)).trans ?_)
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp]
  linarith

private theorem twin_eventual {w : ℕ → ℕ} (hw : LogWidth w) :
    ∀ᶠ n in atTop, 4 * w n ≤ n ∧ 10000000000 ≤ sqrt (w n) := by
  have hw' := tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hw.tends)
  have hn' : Tendsto (fun n : ℕ => sqrt n) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨a, b, _, hb, ht⟩ := hw
  filter_upwards [ht, hw'.eventually (eventually_ge_atTop 10000000000),
    hn'.eventually (eventually_ge_atTop (8*b))] with n h hw hn
  refine ⟨?_, hw⟩
  have hlog := log_le_self (sqrt_nonneg (n : ℝ))
  rw [log_sqrt (Nat.cast_nonneg _)] at hlog
  have hh : 4 * (w n : ℝ) ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left hlog hb.le, h.2.2.2,
      mul_le_mul_of_nonneg_right hn (sqrt_nonneg n), sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast hh

theorem twin_limit {w : ℕ → ℕ} (hw : LogWidth w) :
    (∀ᶠ n in atTop, 1 < twinSize n (w n) ∧ twinSize n (w n) ≤ n/4 ∧
      w n ≤ ⌊twinCut n (w n)⌋₊ ∧ ⌊twinCut n (w n)⌋₊ + 2*twinSize n (w n) ≤ n) ∧
    Tendsto (fun n => twinBound n (w n) ⌊twinCut n (w n)⌋₊ (twinSize n (w n)))
      atTop (𝓝 0) := by
  constructor
  · filter_upwards [twin_eventual hw] with n h
    obtain ⟨hs, hu, hd, hds, _⟩ := twin_parameters h.1 h.2
    exact ⟨hs, hu, hd, hds⟩
  · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-(1/1000:ℝ))).le
      (exp_lt_one_iff.mpr (by norm_num))
    refine squeeze_zero' (Eventually.of_forall fun _ => by unfold twinBound; positivity) ?_ ht
    filter_upwards [twin_eventual hw, eventually_gt_atTop 0] with n h hn
    obtain ⟨hs, _, _, _, hsize, hcut⟩ := twin_parameters h.1 h.2
    rw [← exp_nat_mul, mul_comm]
    exact twin_exp_bound hn hs h.2 hsize hcut

end ProofComplexity
