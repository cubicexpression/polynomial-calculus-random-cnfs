module
public import ProofComplexity.Entropy

/-! Common rounding conditions for the ordered batch count. -/
@[expose] public section
namespace ProofComplexity
open Real Filter
variable {n k : ℕ}

noncomputable def eightCut (n k : ℕ) : ℝ :=
  claimCut (999 * log k) n k

theorem alpha_bounds : 7/10 ≤ sqrt (log 2) ∧ sqrt (log 2) ≤ 95/100 := by
  have lo := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [log_div one_ne_zero (by norm_num), log_one] at lo
  have hi := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/(3/2))
  rw [log_div (by norm_num) (by norm_num)] at hi
  have hi' := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)
  exact ⟨(le_sqrt (by norm_num) (by linarith)).mpr (by linarith),
    sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩⟩

theorem LogWidth.scales {w : ℕ → ℕ} (hw : LogWidth w) :
    ∀ᶠ n in atTop, 0 < w n ∧ 10 * w n ≤ n ∧ 1000000000000 ≤ sqrt (w n) ∧
      30 ≤ log (w n) := by
  have ht := (tendsto_natCast_atTop_iff (R := ℝ)).mpr hw.tends
  have hn' : Tendsto (fun n : ℕ => sqrt n) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨a, b, _, hb, hg⟩ := hw
  filter_upwards [hg, (tendsto_sqrt_atTop.comp ht).eventually (eventually_ge_atTop 1000000000000),
    hn'.eventually (eventually_ge_atTop (20*b)),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 30)] with n h hz hn hp
  refine ⟨h.1, ?_, hz, hp⟩
  have hlog := log_le_self (sqrt_nonneg (n : ℝ))
  rw [log_sqrt (Nat.cast_nonneg _)] at hlog
  have hh : 10 * (w n : ℝ) ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left hlog hb.le, h.2.2.2,
      mul_le_mul_of_nonneg_right hn (sqrt_nonneg n), sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast hh

theorem ordered_parameters {C : ℝ} (hk : 0 < k) (hkn : 10*k ≤ n)
    (hz : 1000000000000 ≤ sqrt k) (hp : 30 ≤ log k) (hc : 0 ≤ C) (hc' : C ≤ 999 * log k) :
    let W := (n:ℝ) / sqrt k
    let d := ⌊claimCut C n k⌋₊
    let r := (n:ℝ)/2 - d
    let t := ⌊r⌋₊
    let h := ⌈(n:ℝ)/k⌉₊
    0 ≤ claimCut C n k ∧ n^2 ≤ 3*d*(n-k) ∧ 0 ≤ r ∧ (t:ℝ) ≤ W ∧
    t ≤ witnessLimit n k ∧ d+t ≤ n ∧ 0 < h ∧ (h:ℝ) ≤ W ∧ (h:ℝ) ≤ 2*n/k ∧
    100 ≤ W ∧ (witnessLimit n k:ℝ) ≤ 11/10*W := by
  intro W d r t h
  have hn : 0 < n := by omega
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have hnr : (10:ℝ)*k ≤ n := by exact_mod_cast hkn
  have hz0 : 0 < sqrt k := by linarith
  have hz2 := sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
  have hW : 100 ≤ W := (le_div_iff₀ hz0).mpr (by nlinarith)
  have hsmall : 100 * W ≤ n := by
    unfold W
    rw [← mul_div_assoc, div_le_iff₀ hz0]
    nlinarith [mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α := ℝ) n)]
  have hlog : 100000 * log k ≤ sqrt k := by
    have he := log_le_self (sqrt_nonneg (sqrt k))
    rw [log_sqrt (sqrt_nonneg _), log_sqrt (Nat.cast_nonneg _)] at he
    have hz' : 1000000 ≤ sqrt (sqrt k) :=
      (le_sqrt (by norm_num) (sqrt_nonneg _)).mpr (by linarith)
    nlinarith [sq_sqrt (sqrt_nonneg (k:ℝ))]
  have hratio : sqrt k * ((n:ℝ)/k) = W := by
    unfold W
    field_simp
    exact hz2
  have hgap : (log k + C)*n/k ≤ W/100 := by
    rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_right (show log k + C ≤ sqrt k / 100 by linarith)
      (show 0 ≤ (n:ℝ)/k by positivity)]
  have low : (n:ℝ)/2 - 96/100*W ≤ claimCut C n k := by
    unfold claimCut
    rw [mul_div_assoc]
    change _ ≤ (n:ℝ)/2 - sqrt (log 2) * W - _
    linarith [mul_le_mul_of_nonneg_right alpha_bounds.2 (show 0 ≤ W by linarith)]
  have hpos : 0 ≤ claimCut C n k := by linarith
  have high : (d:ℝ) ≤ (n:ℝ)/2 := by
    refine (Nat.floor_le hpos).trans ?_
    unfold claimCut
    have := show 0 ≤ log k by linarith
    exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
  have hd : claimCut C n k < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have hrr : 0 ≤ r := sub_nonneg.mpr high
  have htr : (t:ℝ) ≤ r := Nat.floor_le hrr
  have ht : (t:ℝ) ≤ W := by unfold r at htr; linarith
  have hw : W ≤ (witnessLimit n k:ℝ) := Nat.le_ceil _
  have hh : (h:ℝ) ≤ 2*n/k := by
    rw [mul_div_assoc]
    have : 1 ≤ (n:ℝ)/k := (one_le_div hkr).mpr (by linarith)
    linarith [show (h:ℝ) < (n:ℝ)/k + 1 from Nat.ceil_lt_add_one (by positivity)]
  refine ⟨hpos, ?_, hrr, ht, by exact_mod_cast ht.trans hw, ?_,
    Nat.ceil_pos.mpr (by positivity), ?_, hh, hW, ?_⟩
  · have ha : 4 * n ≤ 10*d := by
      have : 4 * (n:ℝ) ≤ 10*d := by linarith
      exact_mod_cast this
    nlinarith [Nat.mul_le_mul ha (show 9*n ≤ 10*(n-k) by omega)]
  · have hr : (d:ℝ)+t ≤ n := by unfold r at htr; linarith
    exact_mod_cast hr
  · rw [mul_div_assoc] at hh
    linarith [mul_le_mul_of_nonneg_right hz (show 0 ≤ (n:ℝ)/k by positivity)]
  · have hL : (witnessLimit n k:ℝ) < W+1 := Nat.ceil_lt_add_one (by positivity)
    linarith

theorem ordered_saving {C A : ℝ} (hk : 0 < k) (hkn : 10*k ≤ n)
    (hz : 1000000000000 ≤ sqrt k) (hp : 30 ≤ log k)
    (hc : 0 < C) (hc' : C ≤ 999*log k)
    (ha : A ≤ (2*sqrt (log 2)*C - 940 - 4*log k)*((n:ℝ)/sqrt k)) :
    let d := ⌊claimCut C n k⌋₊
    let r := (n:ℝ)/2 - d
    let t := ⌊r⌋₊
    let h := ⌈(n:ℝ)/k⌉₊
    n * log 2 + (840*(witnessLimit n k:ℝ)+t)*log 2 +
        (2*(t+(h:ℝ))*(1+log k) - k*r^2/n + k/(n:ℝ)*(1+t*(h:ℝ))) +
        A ≤ -sqrt n := by
  intro d r t h
  let W := (n:ℝ)/sqrt k
  have hn : 0 < n := by omega
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨hx, _, _, ht, _, _, _, hh, hh', hw, hL⟩ :=
    ordered_parameters hk hkn hz hp hc.le hc'
  have h0 : 0 ≤ W := by unfold W; positivity
  have hE : n * log 2 - k*r^2/n + 2 * sqrt (log 2) * W * log k ≤
      -2 * sqrt (log 2) * C * W := by
    have he := entropyE_le hc hn hk
    unfold entropyE at he
    rw [← Int.natCast_floor_eq_floor hx, Int.cast_natCast] at he
    exact he.trans (sub_le_self _ (by positivity))
  have h1 : sqrt n ≤ W := by
    rw [show W = (n:ℝ)/sqrt k from rfl, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by exact_mod_cast (show k ≤ n by omega)))
      (sqrt_nonneg _)).trans_eq (mul_self_sqrt (by positivity))
  have h2 : k/(n:ℝ)*(1+t*(h:ℝ)) ≤ 1+2*W := by
    have hk' : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
    have ha : k/(n:ℝ) ≤ 1 := (div_le_one hnr).mpr hk'
    have hb : k/(n:ℝ)*h ≤ 2 := (mul_le_mul_of_nonneg_left hh' (by positivity :
        0 ≤ k/(n:ℝ))).trans_eq (by field_simp)
    have : (t:ℝ) ≤ W := ht
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) t)]
  have h3 : (840*(witnessLimit n k:ℝ)+t)*log 2 ≤ 925*W := by
    have hle : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have hll : (witnessLimit n k:ℝ) ≤ 11/10 * W := hL
    have htt : (t:ℝ) ≤ W := ht
    linarith [mul_le_mul_of_nonneg_left hle
      (show 0 ≤ 840*(witnessLimit n k:ℝ)+t by positivity)]
  have h5 : 2*(t+(h:ℝ))*(1+log k) ≤ 4*W*(1+log k) := by
    have htt : (t:ℝ) ≤ W := ht
    have hhh : (h:ℝ) ≤ W := hh
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hw' : 100 ≤ W := hw
  have h6 := mul_nonneg (show 0 ≤ sqrt (log 2) * W by positivity) (show 0 ≤ log k by linarith)
  change A ≤ (2*sqrt (log 2)*C - 940 - 4*log k)*W at ha
  linarith only [h1,h2,h3,h5,hw',h6,hE,ha]

/-- The unrestricted price is absorbed by the original correction of Round 8. -/
theorem eight_saving (hk : 0 < k) (hkn : 10*k ≤ n)
    (hz : 1000000000000 ≤ sqrt k) (hp : 30 ≤ log k) :
    let d := ⌊eightCut n k⌋₊
    let r := (n:ℝ)/2 - d
    let t := ⌊r⌋₊
    let h := ⌈(n:ℝ)/k⌉₊
    n * log 2 + (840*(witnessLimit n k:ℝ)+t)*log 2 +
        (2*(t+(h:ℝ))*(1+log k) - k*r^2/n + k/(n:ℝ)*(1+t*(h:ℝ))) +
        (log k+2)*(840*witnessLimit n k) ≤ -sqrt n := by
  intro d r t h
  have hc : 0 < 999 * log k := by linarith
  refine ordered_saving hk hkn hz hp hc le_rfl ?_
  obtain ⟨_,_,_,_,_,_,_,_,_,hw,hL⟩ := ordered_parameters hk hkn hz hp hc.le le_rfl
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL
    (by norm_num : (0:ℝ) ≤ 840)) (by linarith : 0 ≤ log k+2)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right alpha_bounds.1 (show 0 ≤ log k by linarith)]

end ProofComplexity
