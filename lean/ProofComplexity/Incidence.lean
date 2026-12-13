module

public import ProofComplexity.Law
public import ProofComplexity.Conditioning
public import ProofComplexity.Disconnected

/-! Round 14. Uniform incidence over adaptive choices of both sets. -/

@[expose] public section
namespace ProofComplexity
open scoped Classical
open Finset

variable {n k J r : ℕ}

theorem count_cover {α β : Type} [Fintype α] {P : α → Prop} [Fintype {x // P x}]
    (s : Finset β) (Q : β → α → Prop) [∀ i, Fintype {x // Q i x}] {a b : ℕ} (hs : s.card ≤ a)
    (cover : ∀ x, P x → ∃ i ∈ s, Q i x)
    (bound : ∀ i ∈ s, Fintype.card {x // Q i x} ≤ b) :
    Fintype.card {x // P x} ≤ a * b := by
  rw [Fintype.card_subtype]
  let E := fun i => univ.filter (Q i)
  have he : ∀ i ∈ s, (E i).card ≤ b := by simpa only [Fintype.card_subtype, E] using bound
  refine (card_le_card ?_).trans ((card_biUnion_le_card_mul s E b he).trans
    (Nat.mul_le_mul_right b hs))
  intro x hx
  obtain ⟨i, hi, hq⟩ := cover x (mem_filter.mp hx).2
  exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hq⟩⟩

theorem signs_le (k : ℕ) (T : Finset (Fin n)) (ht : T.card ≤ k) :
    Fintype.card {x : Draw n k // x.1.val = T} ≤ 2^k := by
  let f : {x : Draw n k // x.1.val = T} → ↥T.powerset :=
    fun x => ⟨x.val.2.val, mem_powerset.mpr
      ((mem_powerset.mp x.val.2.property).trans x.property.subset)⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨⟨s, hs⟩, ⟨v, hv⟩⟩, he⟩ ⟨⟨⟨t, ht⟩, ⟨w, hw⟩⟩, he'⟩ h
    change s = T at he
    change t = T at he'
    have hvw : v = w := congrArg Subtype.val h
    subst s t v
    rfl
  refine (Fintype.card_le_of_injective f inj).trans ?_
  rw [Fintype.card_coe, card_powerset]
  exact Nat.pow_le_pow_right (by decide) ht

/-- Mark an element in the intersection and choose the remaining k-1 variables. -/
theorem incidence_draw_count (S U : Finset (Fin n)) (hs : S.card ≤ J) (hu : U.card ≤ 2*k) :
    Fintype.card {x : Draw n k // x.1.val ⊆ S ∧ ¬ Disjoint x.1.val U} ≤
      2*k * (J-1).choose (k-1) * 2^k := by
  rw [Nat.mul_assoc (2*k)]
  refine count_cover (α := Draw n k) (U ∩ S) (fun i x => x.1.val ⊆ S ∧ i ∈ x.1.val)
    ((card_le_card inter_subset_left).trans hu) ?_ ?_
  · intro x hx
    obtain ⟨i, hi, hiU⟩ := not_disjoint_iff.mp hx.2
    exact ⟨i, mem_inter.mpr ⟨hiU, hx.1 hi⟩, hx.1, hi⟩
  intro i hi
  refine count_cover (α := Draw n k) ((S.erase i).powersetCard (k-1))
    (fun T x => x.1.val = insert i T) ?_ ?_ ?_
  · rw [card_powersetCard, card_erase_of_mem (mem_inter.mp hi).2]
    exact Nat.choose_le_choose _ (Nat.sub_le_sub_right hs _)
  · intro x hx
    refine ⟨x.1.val.erase i, mem_powersetCard.mpr ⟨erase_subset_erase i hx.1, ?_⟩,
      (insert_erase hx.2).symm⟩
    rw [card_erase_of_mem hx.2, x.1.property]
  · intro T ht
    by_cases hk : k = 0
    · subst k
      have := card_pos.mpr (show U.Nonempty from ⟨i, (mem_inter.mp hi).1⟩)
      omega
    apply signs_le
    have := (mem_powersetCard.mp ht).2
    exact (card_insert_le _ _).trans (by omega)

theorem count_selected (D : Draw n k → Prop) [DecidablePred D]
    (I : Finset (Fin (n * 2^k))) :
    Fintype.card {ω : Sample n k // ∀ j, j ∈ I → D (ω j)} =
      Fintype.card {x // D x} ^ I.card * (n.choose k * 2^k) ^ (n * 2^k - I.card) := by
  refine (Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun j x => j ∈ I → D x))).trans ?_
  rw [Fintype.card_pi]
  have h (j : Fin (n * 2^k)) :
      Fintype.card {x : Draw n k // j ∈ I → D x} =
        if j ∈ I then Fintype.card {x // D x} else Fintype.card (Draw n k) := by
    by_cases hj : j ∈ I <;> simp [hj]
  simp only [h]
  rw [prod_ite, card_draw, show univ.filter (fun i => i ∉ I) = Iᶜ by ext; simp]
  simp [card_compl]

theorem count_many (D : Clause (Fin n) → Prop) [DecidablePred D] (r : ℕ) {b : ℕ}
    (hd : Fintype.card {x : Draw n k // D (drawClause x)} ≤ b) :
    Fintype.card {ω : Sample n k // r ≤ ((formula ω).filter D).card} ≤
      (n*2^k).choose r * (b^r * (n.choose k * 2^k)^(n*2^k-r)) := by
  refine count_cover (α := Sample n k) ((univ : Finset (Fin (n*2^k))).powersetCard r)
    (fun I ω => ∀ j, j ∈ I → D (drawClause (ω j))) (by simp) ?_ ?_
  · intro ω h
    let A := univ.filter fun j => D (drawClause (ω j))
    have he : (formula ω).filter D ⊆ A.image (fun j => drawClause (ω j)) := by
      intro c hc
      obtain ⟨hc, hD⟩ := mem_filter.mp hc
      obtain ⟨j, rfl⟩ := mem_formula.mp hc
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hD⟩, rfl⟩
    obtain ⟨I, hi, hr⟩ := exists_subset_card_eq (h.trans ((card_le_card he).trans card_image_le))
    exact ⟨I, mem_powersetCard.mpr ⟨subset_univ _, hr⟩, fun j hj => (mem_filter.mp (hi hj)).2⟩
  · intro I hi
    rw [count_selected (fun x => D (drawClause x)) I, (mem_powersetCard.mp hi).2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd _)

def IncidenceFailure (J r : ℕ) (ω : Sample n k) : Prop :=
  ¬ ∀ S : Finset (Fin n), S.card ≤ J → IncidenceCap (formula ω) S k r

theorem incidence_failure_count (n k J r : ℕ) :
    Fintype.card {ω : Sample n k // IncidenceFailure J r ω} ≤
      2^n * ((∑ i ∈ range (2*k+1), n.choose i) * ((n*2^k).choose r *
        ((2*k * (J-1).choose (k-1) * 2^k)^r * (n.choose k * 2^k)^(n*2^k-r)))) := by
  refine count_cover (univ.filter fun S : Finset (Fin n) => S.card ≤ J)
    (fun S ω => ¬ IncidenceCap (formula ω) S k r)
    ((card_filter_le _ _).trans (by simp)) ?_ ?_
  · intro ω h
    unfold IncidenceFailure at h
    push Not at h
    obtain ⟨S, hs, h⟩ := h
    exact ⟨S, mem_filter.mpr ⟨mem_univ _, hs⟩, h⟩
  intro S hs
  let sets (i : ℕ) := (univ : Finset (Fin n)).powersetCard i
  refine count_cover ((range (2*k+1)).biUnion sets)
    (fun U ω => r ≤ ((formula ω).filter fun c => c.vars ⊆ S ∧ ¬ Disjoint c.vars U).card) ?_ ?_ ?_
  · exact card_biUnion_le.trans_eq (by simp [sets])
  · intro ω h
    unfold IncidenceCap at h
    push Not at h
    obtain ⟨U, hu, hv⟩ := h
    exact ⟨U, mem_biUnion.mpr ⟨U.card, mem_range.mpr (Nat.lt_succ_of_le hu),
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩, hv⟩
  · intro U hu
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp hu
    have hU : U.card ≤ 2*k := (mem_powersetCard.mp he).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hi))
    exact count_many (k := k) (fun c => c.vars ⊆ S ∧ ¬ Disjoint c.vars U) r
      (incidence_draw_count S U (mem_filter.mp hs).2 hU)

theorem choose_exp_le {r n : ℕ} (_hr : 0 < r) :
    (n.choose r : ℝ) ≤ (Real.exp 1 * n / r)^r := by
  by_cases h : r ≤ n
  · rw [← div_mul_eq_mul_div]
    exact (single_le_sum (f := fun i => (n.choose i : ℝ)) (fun _ _ => by positivity)
      (self_mem_range_succ r)).trans (Real.sum_choose_le_exp_pow h)
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    positivity

private theorem incidence_mean (hk : 0 < k) (hkn : 2*k ≤ n) (hj : 2*J ≤ n) :
    (↑(n*2^k : ℕ) : ℝ) * ↑(2*k * (J-1).choose (k-1) * 2^k : ℕ) ≤
      (4 * (k : ℝ)^2) * ↑(n.choose k * 2^k : ℕ) := by
  have hn : 1 < n := by omega
  have hhalf : (↑(J-1 : ℕ) : ℝ) / ↑(n-1 : ℕ) ≤ 1/2 := by
    have hpos : (0 : ℝ) < ↑(n-1 : ℕ) := by exact_mod_cast (show 0 < n-1 by omega)
    rw [div_le_div_iff₀ hpos (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show (J-1)*2 ≤ 1*(n-1) by omega)
  have h := (choose_frac_le (k-1) (show J-1 ≤ n-1 by omega)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhalf _) (by positivity))
  have hid : (n : ℝ) * ↑((n-1).choose (k-1)) = ↑(n.choose k) * (k : ℝ) := by
    have h' := Nat.add_one_mul_choose_eq (n-1) (k-1)
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hk] at h'
    exact_mod_cast h'
  have hp : (2 : ℝ)^k * (1/2 : ℝ)^(k-1) = 2 := by
    conv => lhs; lhs; rw [← Nat.sub_add_cancel hk, pow_succ]
    rw [mul_right_comm, ← mul_pow]
    norm_num
  push_cast
  grw [h]
  apply le_of_eq
  calc
    _ = 2 * k * ((n : ℝ) * ↑((n-1).choose (k-1))) * (2^k * (1/2 : ℝ)^(k-1)) * 2^k := by ring
    _ = 4 * (k : ℝ)^2 * (↑(n.choose k) * 2^k) := by rw [hp, hid]; ring

private theorem normalize_count {M b t : ℕ} {a : ℝ} (ht : 0 < t) (hr : 0 < r)
    (mean : (M : ℝ) * b ≤ a * t) (ha : 0 ≤ a) :
    (↑(M.choose r * (b^r * t^(M-r)) : ℕ) : ℝ) / ↑(t^M : ℕ) ≤ (Real.exp 1 * a / r)^r := by
  by_cases hrM : r ≤ M
  · push_cast
    rw [div_le_iff₀ (by positivity)]
    grw [choose_exp_le hr]
    have he : Real.exp 1 * M / r * b ≤ Real.exp 1 * a / r * t := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc, mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left mean (by positivity)) (by positivity)
    rw [← mul_assoc, ← mul_pow]
    grw [he]
    rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hrM]
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.cast_zero, zero_div]
    positivity

theorem incidence_prob_le (hk : 0 < k) (hkn : 2*k ≤ n) (hj : 2*J ≤ n) (hr : 0 < r) :
    prob (n := n) (k := k) (IncidenceFailure J r) ≤
      4^n * (Real.exp 1 * (4 * (k : ℝ)^2) / r)^r := by
  have hs : (∑ i ∈ range (2*k+1), n.choose i) ≤ 2^n := by
    rw [← Nat.sum_range_choose]
    exact sum_le_sum_of_subset (range_mono (Nat.succ_le_succ hkn))
  have h := incidence_failure_count n k J r
  grw [hs] at h
  rw [← Nat.mul_assoc, ← Nat.mul_pow, show (2 : ℕ)*2 = 4 by rfl] at h
  rw [prob_eq, card_sample]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (normalize_count
    (Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)) hr
    (incidence_mean hk hkn hj) (by positivity)) (by positivity)

open Filter Topology

private theorem tail_estimate {b : ℝ} (hk : 0 < k) (hn : 1 < (n : ℝ))
    (hb : (k : ℝ) ≤ b * Real.log n)
    (hx : 1536 * Real.exp 1 * b^2 ≤ Real.log n) (hx' : 1 ≤ Real.log n)
    (hr : 8 * (n : ℝ) ≤ r * Real.log n) (hj : 2*J ≤ n) :
    prob (n := n) (k := k) (IncidenceFailure J r) ≤ (4 / Real.exp 4)^n := by
  let x := Real.log n
  have hpos : 0 < x := Real.log_pos hn
  have hr' : 0 < r := by
    by_contra! he
    have : r = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul] at hr
    linarith
  have h₁ : Real.exp 1 * (4 * (k : ℝ)^2) * x ≤ Real.exp (x/2) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (x/2) (by positivity) 4)
    grw [hb]
    norm_num [Nat.factorial]
    change 1536 * Real.exp 1 * b ^ 2 ≤ x at hx
    change Real.exp 1 * (4 * (b * x)^2) * x ≤ (x/2)^4 / 24
    nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ x^3 by positivity)]
  have h₂ : Real.exp 1 * (4 * (k : ℝ)^2) * x * Real.exp (x/2) ≤ n := by
    grw [h₁, ← Real.exp_add]
    rw [add_halves, Real.exp_log (by linarith)]
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hkn : 2 * k ≤ n := by
    have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have h₃ : (2:ℝ) * k ≤ n := calc
      _ ≤ 1 * (4 * (k : ℝ)^2) * 1 := by nlinarith
      _ ≤ _ := by
        refine le_trans ?_ (h₁.trans (Real.exp_le_exp.mpr (show x/2 ≤ x by linarith)))
          |>.trans_eq (Real.exp_log (by linarith))
        gcongr
    exact_mod_cast h₃
  have hratio : Real.exp 1 * (4 * (k : ℝ)^2) / r ≤ Real.exp (-(x/2)) := by
    rw [Real.exp_neg, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hpos
    rw [mul_right_comm]
    exact h₂.trans (by change 8 * (n : ℝ) ≤ r * x at hr; linarith)
  refine (incidence_prob_le hk hkn hj hr').trans ?_
  rw [div_eq_mul_inv 4 (Real.exp 4), ← Real.exp_neg, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  grw [hratio]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
  change 8 * (n : ℝ) ≤ r * x at hr
  linarith

private theorem incidence_floor {C b : ℝ} (hc : 0 < C) (hb : 0 < b)
    (hn : 1 < (n : ℝ)) (hk : 0 < k) (hu : (k : ℝ) ≤ b * Real.log n)
    (hbig : 9 * b / C ≤ (k : ℝ) ^ (1/3 : ℝ))
    (hr : ⌊C * n / (k : ℝ) ^ (2/3 : ℝ)⌋₊ ≤ r) :
    8 * (n : ℝ) ≤ r * Real.log n := by
  have hk' : 0 < (k : ℝ) := by positivity
  have hp : 0 < (k : ℝ) ^ (2/3 : ℝ) := by positivity
  have hlog := Real.log_pos hn
  have h₁ : 9 * (k : ℝ) ^ (2/3 : ℝ) ≤ C * Real.log n := by
    apply le_of_mul_le_mul_left _ hb
    rw [← mul_assoc, mul_comm b (9:ℝ)]
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hbig) hp.le
    rw [mul_right_comm ((k : ℝ) ^ (1/3 : ℝ)), ← Real.rpow_add hk',
      show (1/3:ℝ) + 2/3 = 1 by norm_num, Real.rpow_one] at h
    exact h.trans (by nlinarith)
  have h₂ : 9 * (n : ℝ) ≤ (C * n / (k : ℝ) ^ (2/3 : ℝ)) * Real.log n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) n)]
  have h₃ := Nat.lt_floor_add_one (C * n / (k : ℝ) ^ (2/3 : ℝ))
  have h₄ := (Nat.cast_le (α := ℝ)).mpr hr
  have h₅ := mul_lt_mul_of_pos_right (h₃.trans_le (add_le_add_left h₄ _)) hlog
  linarith [Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) by linarith)]

/-- Uniform incidence at the rounded scale in Round 14. -/
theorem incidence_prob_tendsto_zero {k J r : ℕ → ℕ} {C : ℝ}
    (hk : LogWidth k) (hc : 0 < C) (hj : ∀ᶠ n in atTop, 2 * J n ≤ n)
    (hr : ∀ᶠ n in atTop, ⌊C * n / (k n : ℝ) ^ (2/3 : ℝ)⌋₊ ≤ r n) :
    Tendsto (fun n => prob (n := n) (k := k n) (IncidenceFailure (J n) (r n))) atTop (𝓝 0) := by
  obtain ⟨a, b, ha, hb, hw⟩ := hk
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => (k n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (hw.mono fun _ h => h.2.2.1) (ht.const_mul_atTop ha)
  have ht'' := (tendsto_rpow_atTop (show 0 < (1/3 : ℝ) by norm_num)).comp ht'
  have he : 4 / Real.exp 4 < 1 := by
    rw [div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp 4]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) he)
    (Eventually.of_forall fun _ => prob_nonneg _) ?_
  filter_upwards [hw, hj, hr, ht.eventually (eventually_ge_atTop (1536 * Real.exp 1 * b^2)),
    ht.eventually (eventually_ge_atTop 1), ht''.eventually (eventually_ge_atTop (9*b/C)),
    eventually_gt_atTop 1] with n hw hj hr hx hx' hbig hn
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  exact tail_estimate hw.1 hn' hw.2.2.2 hx hx'
    (incidence_floor hc hb hn' hw.1 hw.2.2.2 hbig hr) hj

end ProofComplexity
