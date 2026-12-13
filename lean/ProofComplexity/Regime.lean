module
public import ProofComplexity.Tree

/-! Eventual parameter bounds for the entire Round 13 iteration. -/

@[expose] public section
namespace ProofComplexity.Records
open Real Filter

private theorem log_tail {w : ℕ → ℕ} (hw : LogWidth w) :
    ∀ᶠ n in atTop, 20 * (log (w n))^12 ≤ sqrt (w n) := by
  have ht := tendsto_log_atTop.comp ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hw.tends)
  have hlim := (tendsto_exp_div_pow_atTop 12).comp
    (ht.atTop_div_const (by norm_num : (0:ℝ) < 2))
  filter_upwards [hw.scales, hlim.eventually (eventually_ge_atTop (20*2^12))] with n hs he
  have hk : 0 < (w n:ℝ) := by exact_mod_cast hs.1
  have hp : 0 < log (w n) := by linarith [hs.2.2.2]
  change 20*2^12 ≤ exp (log (w n)/2) / (log (w n)/2)^12 at he
  rw [exp_half, exp_log hk, le_div_iff₀ (by positivity)] at he
  linarith only [he]

/-- C and X are fixed before choosing the threshold in n. The logarithmic
    width constants are allowed to affect this threshold. -/
theorem eventual_regime {C X : ℝ} (hc : 0 < C) {w : ℕ → ℕ} (hw : LogWidth w) :
    ∀ᶠ n in atTop, let k := w n
                  let d := ⌊claimCut C n k⌋₊
                  let t := ⌊(n:ℝ)/2-d⌋₊
                  let h := ⌈(n:ℝ)/k⌉₊
                  10*k ≤ n ∧ 1000000000000 ≤ sqrt k ∧ 30 ≤ log k ∧
                    C ≤ log k ∧ X ≤ log k ∧ Regime n k (witnessLimit n k) d t h ((n:ℝ)/sqrt k) := by
  have ht := tendsto_log_atTop.comp ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hw.tends)
  filter_upwards [hw.scales, log_tail hw, ht.eventually (eventually_ge_atTop C),
    ht.eventually (eventually_ge_atTop X)] with n hs htail hc' hx
  intro k d t h
  obtain ⟨hk, hkn, hz, hp⟩ := hs
  change C ≤ log k at hc'
  have hn : 0 < n := by omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hz' : 0 < sqrt k := by positivity
  let W := (n:ℝ) / sqrt k
  have hW : 0 ≤ W := by unfold W; positivity
  obtain ⟨_, hu, hr, htt, _, _, _, _, hh, _, hL⟩ :=
    ordered_parameters (k := k) hk hkn hz hp hc.le (by change 30 ≤ log k at hp; linarith)
  refine ⟨hkn, hz, hp, hc', hx, hk, by omega, ?_, ?_, hu, rfl, rfl, htt, hL, ?_, ?_⟩
  · change n^2 ≤ 3*d*(n-k) at hu
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero, zero_mul] at hu
    exact hu.not_gt (by positivity)
  · have htr : (t:ℝ) ≤ (n:ℝ)/2-d := Nat.floor_le hr
    exact_mod_cast (show (2:ℝ)*(d+t:ℝ) ≤ n by linarith)
  · have hwz : W * sqrt k = n := div_mul_cancel₀ _ hz'.ne'
    have h1 : (2:ℝ)*witnessLimit n k ≤ n := by
      change (witnessLimit n k:ℝ) ≤ 11/10*W at hL
      change 1000000000000 ≤ sqrt k at hz
      linarith only [hL, hwz, hW, mul_le_mul_of_nonneg_left hz hW]
    have h2 : n ≤ h*k := by
      exact_mod_cast (div_le_iff₀ hk').mp (show (n:ℝ)/k ≤ h from Nat.le_ceil _)
    exact (show 2*witnessLimit n k ≤ n by exact_mod_cast h1).trans
      (h2.trans (Nat.mul_le_mul_left h (Nat.le_self_pow (by decide : 2 ≠ 0) k)))
  · have he : sqrt k * ((n:ℝ)/k) = W := by
      unfold W
      field_simp
      exact sq_sqrt (Nat.cast_nonneg _)
    change (h:ℝ) ≤ 2*n/k at hh
    rw [mul_div_assoc] at hh
    change 20 * (log k)^12 ≤ sqrt k at htail
    linarith only [he, mul_le_mul_of_nonneg_right hh (show 0 ≤ (log k)^12 by positivity),
      mul_le_mul_of_nonneg_right htail (show 0 ≤ (n:ℝ)/k by positivity)]

end ProofComplexity.Records
