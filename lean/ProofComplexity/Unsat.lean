module
public import ProofComplexity.Law

@[expose] public section
namespace ProofComplexity
open Filter Topology

private theorem first_moment_ratio (n r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    ((2^n * (r * (m - 1))^(n * m) : ℕ) : ℝ) / (((r * m)^(n * m) : ℕ) : ℝ)
      ≤ (2 / Real.exp 1)^n := by
  have hr' : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : 0 ≤ 1 - (1 : ℝ) / m := sub_nonneg.mpr (div_le_one_of_le₀ hm1 (by positivity))
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hm, Nat.cast_one, Nat.cast_ofNat]
  rw [mul_div_assoc, ← div_pow, mul_div_mul_left _ _ hr', sub_div, div_self hm',
    Nat.mul_comm n m, pow_mul, div_eq_mul_inv 2 (Real.exp 1), ← Real.exp_neg, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg h0 _) (Real.one_sub_div_pow_le_exp_neg hm1) _) (by positivity)

/-- The failure probability is exponentially small, uniformly over all feasible widths. -/
theorem sat_prob_le (n k : ℕ) (hk : k ≤ n) :
    prob (fun ω : Sample n k => Sat (formula ω : Set (Clause (Fin n)))) ≤ (2 / Real.exp 1)^n := by
  unfold prob
  rw [card_sample]
  refine le_trans ?_ (first_moment_ratio n (n.choose k) (2^k) (Nat.choose_pos hk) (by positivity))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (sat_count_le n k)) (by positivity)

theorem sat_prob_tendsto_zero (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, k n ≤ n) :
    Tendsto (fun n => prob (fun ω : Sample n (k n) => Sat (formula ω : Set (Clause (Fin n)))))
      atTop (𝓝 0) := by
  have he : 2 / Real.exp 1 < 1 := by
    apply (div_lt_one (Real.exp_pos _)).mpr
    simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) he)
    (Eventually.of_forall fun _ => prob_nonneg _) (hk.mono fun n h => sat_prob_le n (k n) h)

theorem unsat_prob_tendsto_one (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, k n ≤ n) :
    Tendsto (fun n => prob (fun ω : Sample n (k n) => ¬ Sat (formula ω : Set (Clause (Fin n)))))
      atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (sat_prob_tendsto_zero k hk)
  rw [sub_zero] at h
  exact h.congr' (hk.mono fun _ hn => (prob_compl hn _).symm)

end ProofComplexity
