module

public import ProofComplexity.Autarky
public import ProofComplexity.Conditioning
public import ProofComplexity.Incidence

/-! Local Hall expansion for clause sets through a quarter of the variables. -/

@[expose] public section
namespace ProofComplexity
open Finset Filter Topology
open scoped Classical

variable {n k j L : ℕ}

/-- j distinct clauses supported on some j variables. -/
private def hallContainer (j : ℕ) (ω : Sample n k) : Prop :=
  ∃ S : Finset (Fin n), S.card = j ∧
    j ≤ ((formula ω).filter fun c => c.vars ⊆ S).card

private theorem confined_count (n k j : ℕ) :
    Fintype.card {ω : Sample n k // hallContainer j ω} ≤
      n.choose j * ((n*2^k).choose j *
        ((j.choose k * 2^k)^j * (n.choose k * 2^k)^(n*2^k-j))) := by
  refine count_cover ((univ : Finset (Fin n)).powersetCard j)
    (fun S ω => j ≤ ((formula ω).filter fun c => c.vars ⊆ S).card) (by simp) ?_ ?_
  · rintro ω ⟨S, hs, h⟩
    exact ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hs⟩, h⟩
  intro S hs
  apply count_many (fun c => c.vars ⊆ S) j
  refine count_cover (S.powersetCard k) (fun T x => x.1.val = T) ?_ ?_ ?_
  · rw [card_powersetCard, (mem_powersetCard.mp hs).2]
  · intro x h
    exact ⟨x.1.val, mem_powersetCard.mpr ⟨h, x.1.property⟩, rfl⟩
  · intro T hT
    exact signs_le k T (mem_powersetCard.mp hT).2.le

private theorem confined_prob (hk : k ≤ n) (hj : j ≤ n) :
    prob (fun ω : Sample n k => hallContainer j ω) ≤
      (n.choose j : ℝ) * (((n*2^k).choose j : ℝ) * (((j : ℝ) / n)^k)^j) := by
  have hpos : 0 < n.choose k * 2^k := Nat.mul_pos (Nat.choose_pos hk) (by positivity)
  have hjM : j ≤ n * 2^k := hj.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hb : (j.choose k : ℝ) * 2^k ≤ ((j : ℝ) / n)^k * ((n.choose k : ℝ) * 2^k) := by
    rw [← mul_assoc, mul_comm _ (n.choose k : ℝ)]
    exact mul_le_mul_of_nonneg_right (choose_frac_le k hj) (by positivity)
  unfold prob
  rw [card_sample]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (Nat.cast_le.mpr (confined_count n k j)).trans ?_
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_assoc, mul_assoc ((n*2^k).choose j : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb j)
    (by positivity)).trans_eq ?_
  rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hjM]

private noncomputable def hallRatio (k : ℕ) := 16 * Real.exp 1 ^ 2 * (1 / 2 : ℝ)^k

private theorem hall_base (hj : 0 < j) (hu : j ≤ n / 4) (hk : 2 ≤ k) :
    Real.exp 1 * n / j * (Real.exp 1 * ((n : ℝ) * 2^k) / j * ((j : ℝ) / n)^k)
      ≤ hallRatio k := by
  have hn : 0 < n := by omega
  have hq : (j : ℝ) / n ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    exact_mod_cast (show j * 4 ≤ n by omega)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc
    _ = 4 * Real.exp 1^2 * (2 * ((j : ℝ) / n))^l := by
      rw [pow_add, pow_add, mul_pow]
      field_simp
      ring
    _ ≤ 4 * Real.exp 1^2 * (1 / 2 : ℝ)^l :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    _ = hallRatio (2+l) := by rw [hallRatio, pow_add]; ring

private theorem confined_le (hk : 2 ≤ k) (hkn : k ≤ n) (hj : 0 < j) (hu : j ≤ n / 4) :
    prob (fun ω : Sample n k => hallContainer j ω) ≤ hallRatio k ^ j := by
  refine (confined_prob hkn (show j ≤ n by omega)).trans ?_
  refine (mul_le_mul (choose_exp_le hj)
    (mul_le_mul_of_nonneg_right (choose_exp_le hj) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← mul_pow, ← mul_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact pow_le_pow_left₀ (by positivity) (hall_base hj hu hk) _

private theorem hall_step (ω : Sample n k) (hu : L+1 ≤ n) (h : HallBad (formula ω) (L+1)) :
    HallBad (formula ω) L ∨ hallContainer (L+1) ω := by
  obtain ⟨B, hB, hsize, hbad⟩ := h
  by_cases hs : B.card ≤ L
  · exact Or.inl ⟨B, hB, hs, hbad⟩
  have he : B.card = L+1 := by omega
  obtain ⟨S, hsub, _, hcard⟩ := exists_subsuperset_card_eq
    (subset_univ (B.biUnion Clause.vars)) (hbad.le.trans he.le)
    (by simpa using hu)
  right
  refine ⟨S, hcard, he.ge.trans (card_le_card ?_)⟩
  intro c hc
  exact mem_filter.mpr ⟨hB hc, (subset_biUnion_of_mem Clause.vars hc).trans hsub⟩

private theorem hall_sum (hk : 2 ≤ k) (hkn : k ≤ n) (hL : L ≤ n/4) :
    prob (fun ω : Sample n k => HallBad (formula ω) L) ≤
      ∑ i ∈ range L, hallRatio k ^ (i+1) := by
  induction L with
  | zero =>
    have hz : (fun ω : Sample n k => HallBad (formula ω) 0) = (fun _ => False) := by
      funext ω
      apply propext
      simp [HallBad]
    rw [hz]
    simp [prob]
  | succ L ih =>
    rw [sum_range_succ]
    refine (prob_mono (fun ω h => hall_step ω (by omega) h)).trans ((prob_union _ _).trans ?_)
    exact add_le_add (ih (by omega)) (confined_le hk hkn (Nat.succ_pos _) hL)

theorem hall_prob_le (hk : 2 ≤ k) (hkn : k ≤ n) (hL : L ≤ n/4)
    (hq : 16 * Real.exp 1 ^ 2 * (1 / 2 : ℝ)^k < 1) :
    prob (fun ω : Sample n k => HallBad (formula ω) L) ≤
      (16 * Real.exp 1 ^ 2 * (1 / 2 : ℝ)^k) / (1 - 16 * Real.exp 1 ^ 2 * (1 / 2 : ℝ)^k) := by
  change hallRatio k < 1 at hq
  have hn : 0 ≤ hallRatio k := by unfold hallRatio; positivity
  refine (hall_sum hk hkn hL).trans ?_
  change _ ≤ hallRatio k / (1 - hallRatio k)
  simp only [pow_succ, ← sum_mul]
  rw [le_div_iff₀ (sub_pos.mpr hq), mul_right_comm, geom_sum_mul_neg]
  exact mul_le_of_le_one_left hn (sub_le_self _ (pow_nonneg hn _))

theorem hall_prob_tendsto_zero (k L : ℕ → ℕ) (hk : LogWidth k)
    (hL : ∀ᶠ n in atTop, L n ≤ n/4) :
    Tendsto (fun n => prob (fun ω : Sample n (k n) => HallBad (formula ω) (L n)))
      atTop (𝓝 0) := by
  obtain ⟨a, b, ha, _, h⟩ := hk
  have hk' : Tendsto k atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    exact tendsto_atTop_mono' _ (h.mono fun _ hn => hn.2.2.1)
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha)
  have hq : Tendsto (fun n => hallRatio (k n)) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).comp hk'
    simpa only [mul_zero, hallRatio, Function.comp_apply] using hp.const_mul (16 * Real.exp 1 ^ 2)
  have hbound := hq.div (tendsto_const_nhds.sub hq) (show (1 : ℝ) - 0 ≠ 0 by simp)
  rw [zero_div] at hbound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => prob_nonneg _) ?_
  filter_upwards [h, hL, hk'.eventually (eventually_ge_atTop 2),
    hq.eventually_lt_const zero_lt_one] with n hn hl h2 hlt
  exact hall_prob_le h2 hn.2.1 hl hlt

end ProofComplexity
