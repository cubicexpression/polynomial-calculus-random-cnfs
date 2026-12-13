module

public import ProofComplexity.Statements
public import ProofComplexity.LocalHall
public import ProofComplexity.Moment

/-! Round 13 arithmetic and conditional implication of a finite description cover. -/

@[expose] public section

namespace ProofComplexity
open Finset Filter Topology Real
open scoped Classical

universe u
variable {n k : ℕ}

theorem LogWidth.tends {w : ℕ → ℕ} (hw : LogWidth w) : Tendsto w atTop atTop := by
  obtain ⟨a, b, ha, _, h⟩ := hw
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  exact tendsto_atTop_mono' _ (h.mono fun _ hn => hn.2.2.1)
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha)

theorem LogWidth.witnessLimit_le {w : ℕ → ℕ} (hw : LogWidth w) :
    ∀ᶠ n in atTop, witnessLimit n (w n) ≤ n/4 := by
  filter_upwards [hw.tends.eventually (eventually_ge_atTop 64), eventually_ge_atTop 8] with n hk hn
  have h : 8 ≤ sqrt (w n) := (le_sqrt (by norm_num) (by positivity)).mpr
    (by norm_num; exact_mod_cast hk)
  rw [witnessLimit, Nat.ceil_le]
  apply (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) h).trans
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast (show n ≤ n/4 * 8 by omega)

/-- E uses the actual signed floor in the claimed degree. -/
noncomputable def entropyE (C : ℝ) (n k : ℕ) : ℝ :=
  n * log 2 - k * ((n : ℝ)/2 - ↑⌊claimCut C n k⌋)^2/n +
    2 * sqrt (log 2) * ((n : ℝ) / sqrt k) * log k

theorem entropyE_le {C : ℝ} (hc : 0 < C) (hn : 0 < n) (hk : 0 < k) :
    entropyE C n k ≤ -2 * sqrt (log 2) * C * ((n : ℝ)/sqrt k) - (log k+C)^2 * n / k := by
  have hl := log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)
  have hf := Int.floor_le (claimCut C n k)
  have h : sqrt (log 2)*n / sqrt k + (log k + C)*n/k ≤ (n : ℝ)/2 - ↑⌊claimCut C n k⌋ := by
    unfold claimCut at hf ⊢
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  unfold entropyE
  refine (add_le_add_left (sub_le_sub_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg k))
      (Nat.cast_nonneg n)) _) _).trans_eq ?_
  rw [add_sq, div_pow, mul_pow, Real.sq_sqrt (log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
    Real.sq_sqrt (Nat.cast_nonneg k)]
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp
  ring

/-- Right endpoints include the last short batch. -/
theorem batch_identity (q : ℕ → ℝ) (m : ℕ) (L : ℝ) :
    2 * ∑ i ∈ range m, q i * (L - ∑ j ∈ range (i+1), q j) =
      L^2 - (L - ∑ i ∈ range m, q i)^2 - ∑ i ∈ range m, (q i)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ q, sum_range_succ (fun i => (q i)^2)]
    ring

private theorem batch_charge {N Z Q : ℝ} (hn : 0 < N) (hk : 0 < Z) (hq : 0 < Q) :
    Q * (1 + log (N/Q)) ≤ N/Z + Q * log Z := by
  have h := log_le_sub_one_of_pos (show 0 < N/Q/Z by positivity)
  rw [Real.log_div (by positivity) hk.ne'] at h
  have he : Q * (N / Q / Z) = N / Z := by field_simp
  linarith [mul_le_mul_of_nonneg_left h hq.le]

/-- The two binomial entropy costs and the right endpoint saving. The batch
    count condition permits a short final batch. -/
theorem batch_cost {N Z h L : ℝ} (hn : 0 < N) (hk : 1 ≤ Z) (hh : N/Z ≤ h)
    (q : ℕ → ℝ) (m : ℕ) (hq : ∀ i ∈ range m, 0 < q i ∧ q i ≤ h)
    (ht : (∑ i ∈ range m, q i) = (⌊L⌋ : ℤ)) (hm : m * h ≤ (⌊L⌋ : ℤ) + h) :
    2 * (∑ i ∈ range m, q i * (1 + log (N / q i))) -
      (Z / N) * (2 * ∑ i ∈ range m, q i * (L - ∑ j ∈ range (i+1), q j)) ≤
    2 * ((⌊L⌋ : ℤ) + h) * (1 + log Z) - Z * L^2 / N +
      (Z / N) * (1 + (⌊L⌋ : ℤ) * h) := by
  have hz : 0 < Z := zero_lt_one.trans_le hk
  have h1 := sum_le_sum (s := range m) fun i hi => batch_charge hn hz (hq i hi).1
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul, ht] at h1
  have h2 : ∑ i ∈ range m, (q i)^2 ≤ (⌊L⌋ : ℤ) * h := by
    rw [← ht, sum_mul]
    exact sum_le_sum fun i hi => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hq i hi).2 (hq i hi).1.le
  have h3 : (L - (⌊L⌋ : ℤ))^2 ≤ 1 := by
    have := Int.lt_floor_add_one L
    nlinarith [Int.floor_le L]
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h3 h2) (show 0 ≤ Z/N by positivity)
  have h5 := mul_nonneg (show 0 ≤ h by exact (div_pos hn hz).le.trans hh) (log_nonneg hk)
  have h6 := (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg m)).trans hm
  rw [batch_identity, ht, show Z * L^2 / N = Z / N * L^2 by ring]
  linarith

private theorem log_sq {x : ℝ} (hx : 1 ≤ x) : (log x)^2 ≤ 4*x := by
  have he := Real.log_le_self (Real.sqrt_nonneg x)
  rw [log_sqrt (zero_le_one.trans hx)] at he
  have h := pow_le_pow_left₀ (by have := log_nonneg hx; positivity) he 2
  rw [sq_sqrt (zero_le_one.trans hx)] at h
  linarith

/-- Summation from the smallest live scale upwards works for every stopping depth. -/
theorem retirement_sum (X : ℝ) (hx : 1 ≤ X) (m : ℕ) :
    (∑ i ∈ range m, log (X * 2^i)^2 / (X * 2^i)^2) ≤ 8 / X := by
  have hx' : 0 < X := zero_lt_one.trans_le hx
  trans ∑ i ∈ range m, 4 / X * ((1:ℝ)/2)^i
  · refine sum_le_sum fun i _ => ?_
    refine (div_le_div_of_nonneg_right
      (log_sq (one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ (by norm_num)))) (sq_nonneg _)).trans_eq ?_
    rw [div_pow, one_pow]
    field_simp
  · rw [← mul_sum]
    have h := geom_sum_mul_neg ((1:ℝ)/2) m
    have hsum : ∑ i ∈ range m, ((1:ℝ)/2)^i ≤ 2 := by
      linarith [pow_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) m]
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 4 / X)).trans_eq ?_
    ring

/-- The factors for the two unordered batches, including cancellation of 2^(k q)
    against the inside probability. Outside exceptions are priced separately. -/
theorem batch_factor {n k q : ℕ} (hn : 0 < n) (hq : 0 < q) {u : ℝ} (hu : 0 ≤ u) :
    (n.choose q : ℝ) * ((n*2^k).choose q : ℝ) * ((u/n)^k)^q ≤
      exp (2*q*(1+log ((n : ℝ)/q)) - 2*k*q*((n : ℝ)/2-u)/n) := by
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (choose_exp_le hq) (choose_exp_le hq) (by positivity) (by positivity))
    (by positivity)).trans ?_
  let r := exp 1 * n / q
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, ← mul_pow]
  have he : r = exp (1 + log ((n : ℝ)/q)) := by
    rw [exp_add, exp_log (by positivity), ← mul_div_assoc]
  have hx : (2:ℝ) * (u/n) ≤ exp (2 * (u/n) - 1) := by
    simpa using add_one_le_exp (2 * (u/n) - 1)
  calc
    _ = (r^2 * (2 * (u/n))^k)^q := by unfold r; rw [mul_pow]; ring
    _ ≤ (r^2 * exp (2 * (u/n) - 1)^k)^q :=
      pow_le_pow_left₀ (by unfold r; positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx k) (sq_nonneg _)) _
    _ = _ := by
      rw [he, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_nat_mul]
      congr 1
      field_simp
      ring

private theorem overhead_aux {a p r v W t h : ℝ} (ha : a ≤ 1) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hW : 1 ≤ W) (hv : 0 ≤ v) (hvr : v*r = 1) (hh : h ≤ 2*r) (hh0 : 0 ≤ h)
    (ht : 0 ≤ t) (ht' : t ≤ a*W + 2*p*r + 1) (hp' : p*r ≤ 2*W) (hp2 : p^2*r ≤ 16*W) :
    2 * (t+h) * (1+p) + v * (1+t*h) ≤ 2*a*W*p + 210*W := by
  have hpr := mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ r)
  have hx : t+h ≤ a*W + 5*p*r := by linarith
  have hy : t+h ≤ 11*W := by
    linarith [mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ W)]
  have hz : v * (1+t*h) ≤ 1 + 2*t := by
    have hvh := mul_le_mul_of_nonneg_left hh hv
    have hv' := mul_le_mul_of_nonneg_left hr hv
    linarith [mul_le_mul_of_nonneg_left (show v*h ≤ 2 by linarith) ht]
  linarith [mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ p)]

/-- An absolute rounding budget once log k exceeds both 1 and the fixed cutoff
    constant. Here L is the true half-set deficit and t is its integer floor. -/
theorem batch_overhead {C : ℝ} {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hp : 1 ≤ log k) (hc : C ≤ log k)
    {L t h : ℝ} (hL : L = (n : ℝ)/2 - ↑⌊claimCut C n k⌋)
    (ht : t = ↑⌊L⌋) (ht0 : 0 ≤ t) (hh : h = (↑⌈(n : ℝ)/k⌉₊ : ℝ)) :
    n * log 2 + (2 * (t+h) * (1+log k) - k * L^2 / n + (k / (n:ℝ)) * (1 + t*h)) ≤
      entropyE C n k + 210 * ((n : ℝ)/sqrt k) := by
  let r := (n : ℝ)/k
  let z := sqrt k
  let W := (n : ℝ)/z
  let a := sqrt (log 2)
  have hn : 0 < n := hk.trans_le hkn
  have hz : 1 ≤ z := (Real.le_sqrt zero_le_one (by positivity)).mpr
    (by rw [one_pow]; exact_mod_cast hk)
  have hr : 1 ≤ r := (one_le_div (by positivity)).mpr (by exact_mod_cast hkn)
  have hzr : z*r = W := by
    unfold W r z
    field_simp
    rw [sq_sqrt (by positivity)]
  have hW : 1 ≤ W := hzr ▸ one_le_mul_of_one_le_of_one_le hz hr
  have hp1 : log k ≤ 2*z := by
    unfold z
    linarith [log_sqrt (Nat.cast_nonneg (α := ℝ) k), Real.log_le_self (sqrt_nonneg (k : ℝ))]
  have hp2 : (log k)^2 ≤ 16*z := by
    have hx := log_sq hz
    unfold z at hx ⊢
    rw [log_sqrt (by positivity)] at hx
    linarith
  have ha : a ≤ 1 := (sqrt_le_iff.mpr ⟨by norm_num,
    by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]⟩)
  have ht' : t ≤ a*W + 2*log k*r + 1 := by
    have hf := Int.lt_floor_add_one (claimCut C n k)
    have hcut : claimCut C n k = (n : ℝ)/2 - a*W - (log k + C)*r := by
      unfold claimCut a W z r
      ring
    have hupper : t ≤ L := ht.trans_le (Int.floor_le L)
    rw [hcut] at hf hL
    linarith [mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ r)]
  have hov := overhead_aux (v := (k : ℝ)/n) ha hp hr hW (by positivity)
    (by unfold r; field_simp) (show h ≤ 2*r by
      rw [hh]
      change (↑⌈r⌉₊ : ℝ) ≤ 2*r
      linarith [Nat.ceil_lt_add_one (show 0 ≤ r by linarith)]) (by rw [hh]; positivity) ht0 ht'
    (by rw [← hzr, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hp1 (by linarith))
    (by rw [← hzr, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hp2 (by linarith))
  unfold a W z at hov
  unfold entropyE
  rw [hL]
  linarith

/-- A description is specified before exposure. There is one permitted pool
    and one exact outside count per indexed row. The test failures and final
    descriptions need not be disjoint or nested. -/
def EntropyCover (C K : ℝ) (n k : ℕ) : Prop :=
  ∃ (m : ℕ) (V P : Fin m → Fin (n*2^k) → Finset (Fin n)) (e : Fin m → Fin (n*2^k) → ℕ)
    (tests : Fin n → Finset (Sample n k)),
    (∀ j i, e j i ≤ k) ∧
    (∀ ω : Sample n k, LeanMedium (formula ω) (witnessLimit n k) ⌊claimCut C n k⌋₊ →
      (∃ i, ω ∈ tests i) ∨ ∃ j, ω ∈ rowSamples (V j) (P j) (e j)) ∧
    (∀ i, ((tests i).card : ℝ) ≤ Fintype.card (Sample n k) * (3 * exp (-(n / sqrt k)))) ∧
    (∑ j, ∏ i, ((P j i \ V j i).card.choose (e j i) * (2 : ℝ)^k) *
      (V j i).card.choose (k-e j i)) ≤
      Fintype.card (Sample n k) * exp (entropyE C n k + K*(n / sqrt k))

/-- The overhead is chosen before the cutoff constant and width sequence. -/
def UniformEntropyCover : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ C : ℝ, 0 < C → ∀ w : ℕ → ℕ, LogWidth w →
    ∀ᶠ n in atTop, EntropyCover C K n (w n)

theorem EntropyCover.bound {C K : ℝ} (cover : EntropyCover C K n k)
    (hc : 0 < C) (hk : 0 < k) (hkn : k ≤ n) (hK : K+1 ≤ 2 * sqrt (log 2) * C) :
    prob (fun ω : Sample n k =>
      LeanMedium (formula ω) (witnessLimit n k) ⌊claimCut C n k⌋₊) ≤
      (3 * n + 1) * exp (-sqrt n) := by
  obtain ⟨m, V, P, e, tests, he, hx, ht, hs⟩ := cover
  let rows (j : Fin m) := rowSamples (V j) (P j) (e j)
  let N : ℝ := Fintype.card (Sample n k)
  let w := n / sqrt k
  have hn := hk.trans_le hkn
  have hN : 0 < N := by
    unfold N
    rw [card_sample]
    have := Nat.choose_pos hkn
    positivity
  have hcost : entropyE C n k + K*w ≤ -w := by
    have h := entropyE_le hc hn hk
    have : 0 ≤ w := by unfold w; positivity
    have hsq : 0 ≤ (log k + C)^2 * n / k := by positivity
    change entropyE C n k ≤ -2 * sqrt (log 2) * C * w - _ at h
    linarith [mul_le_mul_of_nonneg_right hK this]
  have hrow : (∑ j, ((rows j).card : ℝ)) ≤ N * exp (-w) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hcost) hN.le)
    exact (sum_congr rfl fun j _ => rowSamples_card (V j) (P j) (e j) (he j)).le.trans hs
  have htest : (∑ i, ((tests i).card : ℝ)) ≤ n * (N * (3 * exp (-w))) := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun i _ => ht i)
  have hw : sqrt n ≤ w := by
    rw [show w = (n : ℝ) / sqrt k from rfl, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hkn))
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))
  unfold prob
  rw [Fintype.card_subtype]
  apply (div_le_iff₀ hN).mpr
  have hsub : (univ.filter fun ω : Sample n k => LeanMedium (formula ω) (witnessLimit n k) ⌊claimCut C n k⌋₊) ⊆
      (univ.biUnion tests ∪ univ.biUnion rows : Finset (Sample n k)) := by
    intro ω h
    rcases hx ω (mem_filter.mp h).2 with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩)
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le)))).trans ?_
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  refine (add_le_add htest hrow).trans ?_
  calc
    _ = (3 * n + 1) * exp (-w) * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hw)) (by positivity)) hN.le

theorem rare_of_cover {C K : ℝ} (hc : 0 < C) (hK : K+1 ≤ 2 * sqrt (log 2) * C)
    (h : ∀ w : ℕ → ℕ, LogWidth w → ∀ᶠ n in atTop, EntropyCover C K n (w n)) :
    RareMedium C := by
  intro w hw
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ => 4 * ((n : ℝ) * exp (-sqrt n))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ht.const_mul 4
  refine squeeze_zero' (Eventually.of_forall fun _ => prob_nonneg _) ?_ hlim
  filter_upwards [h w hw, hw.eventually_valid] with n hcov hw'
  refine (hcov.bound hc hw'.1 hw'.2 hK).trans ?_
  rw [← mul_assoc]
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast hw'.1.trans_le hw'.2
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

theorem round13_of_cover (h : UniformEntropyCover) : Round13.{u} := by
  obtain ⟨K, hK, h⟩ := h
  have ha : 0 < sqrt (log 2) := sqrt_pos_of_pos (log_pos (by norm_num))
  let C := (K + 1) / (2 * sqrt (log 2))
  have hc : 0 < C := by unfold C; positivity
  have hgap : K + 1 ≤ 2 * sqrt (log 2) * C := (div_le_iff₀' (by positivity)).mp le_rfl
  refine ⟨C, hc, claim_transfer hc (rare_of_cover hc hgap (h C hc)) ?_⟩
  exact fun w hw => hall_prob_tendsto_zero _ _ hw hw.witnessLimit_le

end ProofComplexity
