module

public import ProofComplexity.Incidence
public import ProofComplexity.Statements

/-! Round 14. Indexed incidence and simultaneous descent on single supports. -/

@[expose] public section
namespace ProofComplexity
open Finset Filter Topology
open scoped Classical
universe u
variable {n k J r : ℕ}

/-- Choose the two positions of a repeated signed clause and their common value. -/
theorem collision_count (n k : ℕ) :
    Fintype.card {ω : Sample n k // ¬ Function.Injective ω} ≤
      (n*2^k)^2 * ((n.choose k * 2^k) * (n.choose k * 2^k)^(n*2^k-2)) := by
  refine count_cover (α := Sample n k) ((univ : Finset (Fin (n*2^k))).powersetCard 2)
    (fun I ω => ∃ x, ∀ j ∈ I, ω j = x) ?_ ?_ ?_
  · rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  · intro ω h
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i, j, he, hn⟩ := h
    exact ⟨{i,j}, mem_powersetCard.mpr ⟨subset_univ _, card_pair hn⟩, ω j, by simp [he]⟩
  intro I hi
  refine count_cover (α := Sample n k) (univ : Finset (Draw n k))
    (fun x ω => ∀ j ∈ I, ω j = x) (by rw [card_univ, card_draw]) (by simp) ?_
  intro x _
  rw [count_selected (fun y => y = x) I, Fintype.card_subtype_eq, one_pow, one_mul,
    (mem_powersetCard.mp hi).2]

private theorem collision_ratio {M t : ℕ} (hm : 2 ≤ M) (ht : 0 < t) :
    (↑(M^2 * (t * t^(M-2)) : ℕ) : ℝ) / ↑(t^M : ℕ) = (M : ℝ)^2 / t := by
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  conv => rhs; rhs; rw [← Nat.sub_add_cancel hm, pow_add]
  ring

theorem collision_prob_le (hk : 6 ≤ k) (hkn : (2*k)^2 ≤ n) :
    prob (fun ω : Sample n k => ¬ Function.Injective ω) ≤ 1 / n := by
  have hkn' : 2*k ≤ n := by nlinarith
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht := Nat.choose_pos (show k ≤ n by omega)
  have hm : 2 ≤ n*2^k := (show 2 ≤ n by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
  rw [prob_eq, card_sample]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (collision_count n k)) (by positivity)).trans ?_
  rw [collision_ratio hm (Nat.mul_pos ht (by positivity))]
  have h := choose_frac_le k (show k ≤ n by omega)
  rw [Nat.choose_self, Nat.cast_one] at h
  have hbase : (2:ℝ) * k / n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hkn')
  have hpow := pow_le_pow_of_le_one (by positivity) hbase hk
  have hsq : ((2:ℝ)*k)^2 ≤ n := by exact_mod_cast hkn
  push_cast
  calc
    _ ≤ (n : ℝ)^2 * (2 * k / n)^k := by
      rw [div_le_iff₀ (by positivity), mul_div_assoc, mul_pow (2:ℝ) _ k]
      nlinarith only [mul_le_mul_of_nonneg_left h
        (show 0 ≤ ((n : ℝ)*2^k)^2 by positivity)]
    _ ≤ (n : ℝ)^2 * (2 * k / n)^6 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ 1 / n := by
      rw [div_pow]
      field_simp
      rw [← mul_pow, show 6 = 2*3 by rfl, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hsq _

private theorem width_grows {w : ℕ → ℕ} (hw : LogWidth w) :
    Tendsto (fun n => (w n : ℝ)) atTop atTop := by
  obtain ⟨a, _, ha, _, hw⟩ := hw
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono' atTop (hw.mono fun _ h => h.2.2.1) (ht.const_mul_atTop ha)

theorem collision_prob_tendsto_zero {w : ℕ → ℕ} (hw : LogWidth w) :
    Tendsto (fun n => prob (fun ω : Sample n (w n) => ¬ Function.Injective ω)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => prob_nonneg _) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  have h6 := (width_grows hw).eventually (eventually_ge_atTop 6)
  obtain ⟨_, b, _, hb, hw⟩ := hw
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h6, hw, ht.eventually (eventually_ge_atTop (24*b^2))] with n hk hw hx
  apply collision_prob_le (by exact_mod_cast hk)
  have hn : 0 < (n : ℝ) := by exact_mod_cast hw.1.trans_le hw.2.1
  have hlog : 0 ≤ Real.log n := (show 0 ≤ 24*b^2 by positivity).trans hx
  have h : ((2:ℝ)*w n)^2 ≤ n := by
    grw [hw.2.2.2]
    refine le_trans ?_ ((Real.pow_div_factorial_le_exp _ hlog 3).trans_eq (Real.exp_log hn))
    norm_num [Nat.factorial]
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (Real.log n))]
  exact_mod_cast h

/-- The filter counts positions in the original list. -/
def IndexedCap (J r : ℕ) (ω : Sample n k) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ J → ∀ U : Finset (Fin n), U.card ≤ 2*k →
    (univ.filter fun i => (ω i).1.val ⊆ S ∧ ¬ Disjoint (ω i).1.val U).card < r

theorem indexed_cap_iff {ω : Sample n k} (hi : Function.Injective ω) :
    IndexedCap J r ω ↔ ∀ S : Finset (Fin n), S.card ≤ J → IncidenceCap (formula ω) S k r := by
  have hd : Function.Injective (fun i => drawClause (ω i)) := by
    intro i j h
    exact hi ((drawEquiv n k).injective (Subtype.ext h))
  simp only [IndexedCap, IncidenceCap, formula, filter_image, card_image_of_injective _ hd]
  rfl

theorem indexed_failure_tendsto_zero {w J r : ℕ → ℕ} {C : ℝ}
    (hw : LogWidth w) (hc : 0 < C) (hj : ∀ᶠ n in atTop, 2 * J n ≤ n)
    (hr : ∀ᶠ n in atTop, ⌊C * n / (w n : ℝ) ^ (2/3 : ℝ)⌋₊ ≤ r n) :
    Tendsto (fun n => prob (fun ω : Sample n (w n) => ¬ IndexedCap (J n) (r n) ω))
      atTop (𝓝 0) := by
  have h := (collision_prob_tendsto_zero hw).add (incidence_prob_tendsto_zero hw hc hj hr)
  rw [zero_add] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => prob_nonneg _)
    (Eventually.of_forall fun n => le_trans ?_ (prob_union _ _)) h
  apply prob_mono
  intro ω hf
  exact or_iff_not_imp_left.mpr fun hi => mt (indexed_cap_iff (not_not.mp hi)).mpr hf

noncomputable def descentSlack (C : ℝ) (n k : ℕ) : ℕ :=
  ⌊(C/2) * n / (k : ℝ) ^ (2/3 : ℝ)⌋₊

noncomputable def descentTop (C : ℝ) (n k : ℕ) : ℕ :=
  ⌊targetCut C n k⌋₊ + descentSlack C n k

theorem descent_rounding {w : ℕ → ℕ} {C : ℝ} (hw : LogWidth w) (hc : 0 < C) :
    ∀ᶠ n in atTop, 2 * descentTop C n (w n) ≤ n ∧
      (⌊targetCut C n (w n)⌋₊ : ℤ) = ⌊targetCut C n (w n)⌋ := by
  have ht := (tendsto_rpow_atTop (show 0 < (2/3 : ℝ) by norm_num)).comp (width_grows hw)
  filter_upwards [ht.eventually (eventually_ge_atTop (2*C))] with n h
  let x := (w n : ℝ) ^ (2/3 : ℝ)
  change 2*C ≤ x at h
  have hx : 0 < x := by linarith
  have htgt : 0 ≤ targetCut C n (w n) := by
    change 0 ≤ (n : ℝ)/2 - C*n/x
    rw [sub_nonneg, div_le_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨?_, Int.natCast_floor_eq_floor htgt⟩
  have hl := Nat.floor_le htgt
  change _ ≤ (n : ℝ)/2 - C*n/x at hl
  have hr := Nat.floor_le (show 0 ≤ (C/2) * n / x by positivity)
  have ht' : (2:ℝ) * (↑⌊targetCut C n (w n)⌋₊ + ↑⌊(C/2) * n / x⌋₊) ≤ n := by
    have he : (C/2) * n / x = (C*n/x)/2 := by ring
    rw [he] at hr ⊢
    linarith [show 0 ≤ C*n/x by positivity]
  exact_mod_cast ht'

/-- One event for all fields, supports and confined linear combinations. -/
def LocalDescentEvent (C : ℝ) (ω : Sample n k) : Prop :=
  let r := descentSlack C n k
  let J := descentTop C n k
  IndexedCap J r ω ∧
    ∀ (K : Type u) [Field K] (S : Finset (Fin n)), r < S.card → S.card ≤ J →
      confined K ↑(formula ω) S ⊓ sqSpan (ml (Fin n) K) (S.card-r) ≤
        W K ↑(formula ω) (S.card-1)

private theorem formula_cap {ω : Sample n k} (h : IndexedCap J r ω) :
    ∀ S : Finset (Fin n), S.card ≤ J → IncidenceCap (formula ω) S k r := by
  intro S hs U hu
  rw [formula, filter_image]
  exact card_image_le.trans_lt (h S hs U hu)

theorem local_descent_whp {w : ℕ → ℕ} {C : ℝ} (hw : LogWidth w) (hc : 0 < C) :
    Tendsto (fun n => prob (LocalDescentEvent.{u} C : Sample n (w n) → Prop))
      atTop (𝓝 1) := by
  have h := indexed_failure_tendsto_zero (J := fun n => descentTop C n (w n))
    (r := fun n => descentSlack C n (w n)) hw (half_pos hc)
    ((descent_rounding hw hc).mono fun _ hn => hn.1) (Eventually.of_forall fun _ => le_rfl)
  have he (n : ℕ) (ω : Sample n (w n)) :
      LocalDescentEvent.{u} C ω ↔ IndexedCap (descentTop C n (w n)) (descentSlack C n (w n)) ω := by
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    intro K inst S hs hj
    exact local_descent K (fun _ h => (formula_width h).le) (formula_cap h S hj) hs
  have h' := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at h'
  apply h'.congr'
  filter_upwards [hw.eventually_valid] with n hn
  rw [prob_compl hn.2, sub_sub_cancel, show LocalDescentEvent.{u} C =
    (IndexedCap (descentTop C n (w n)) (descentSlack C n (w n)) : Sample n (w n) → Prop)
    from funext fun ω => propext (he n ω)]

end ProofComplexity
