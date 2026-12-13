module

public import ProofComplexity.Conditioning

/-! Negative exponential moment of hits in one uniform set, without replacement. -/

@[expose] public section
namespace ProofComplexity
open Finset Real
variable {n s j : ℕ} {V B : Finset (Fin n)}

/-- Count pairs of a sampled set and a marked j-subset of its nonhits. -/
private theorem nonhit_count (V B : Finset (Fin n)) (hj : j ≤ s) :
    (∑ A ∈ V.powersetCard s, ((A \ B).card.choose j : ℝ)) =
      ((V \ B).card.choose j : ℝ) * (V.card-j).choose (s-j) := by
  trans ∑ A ∈ V.powersetCard s, ∑ T ∈ (V \ B).powersetCard j, if T ⊆ A then (1 : ℝ) else 0
  · refine sum_congr rfl fun A hA => ?_
    have ha := (mem_powersetCard.mp hA).1
    have h : (A \ B).powersetCard j = ((V \ B).powersetCard j).filter (· ⊆ A) := by
      ext T
      simp only [mem_filter, mem_powersetCard, Finset.subset_iff, mem_sdiff] at ha ⊢
      grind
    rw [sum_boole, ← h, card_powersetCard]
  · rw [sum_comm]
    trans ∑ _T ∈ (V \ B).powersetCard j, ((V.card-j).choose (s-j) : ℝ)
    · refine sum_congr rfl fun T hT => ?_
      obtain ⟨ht, he⟩ := mem_powersetCard.mp hT
      rw [sum_boole, card_filter_powersetCard_subset T V s (ht.trans sdiff_subset)
        (he.trans_le hj), he]
    · rw [sum_const, nsmul_eq_mul, card_powersetCard]

private theorem nonhit_bound (V B : Finset (Fin n)) (hj : j ≤ s) :
    (∑ A ∈ V.powersetCard s, ((A \ B).card.choose j : ℝ)) ≤
      (V.card.choose s : ℝ) * (s.choose j : ℝ) * ((V \ B).card / (V.card : ℝ)) ^ j := by
  rw [nonhit_count V B hj, ← Nat.cast_mul (V.card.choose s), Nat.choose_mul hj, Nat.cast_mul,
    mul_right_comm (V.card.choose j : ℝ)]
  exact mul_le_mul_of_nonneg_right (choose_frac_le j (card_le_card sdiff_subset)) (by positivity)

private theorem nonhit_expansion (A B : Finset (Fin n)) (ha : A.card = s) :
    exp (-((A ∩ B).card : ℝ)) = exp (-1)^s *
      ∑ j ∈ range (s+1), (exp 1 - 1)^j * ((A \ B).card.choose j : ℝ) := by
  have he : (A \ B).card + (A ∩ B).card = s := (card_sdiff_add_card_inter A B).trans ha
  trans exp (-1)^s * ((exp 1 - 1) + 1)^(A \ B).card
  · rw [sub_add_cancel, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← he, Nat.cast_add]
    congr 1
    ring
  · rw [add_pow]
    simp only [one_pow, mul_one]
    congr 1
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    rw [mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- B is the union of the tests applied to this draw. No independence of
    individual bits within the draw is assumed. -/
theorem hit_moment (hb : B ⊆ V) (hv : 0 < V.card) (s : ℕ) :
    (∑ A ∈ V.powersetCard s, exp (-((A ∩ B).card : ℝ))) ≤
      (V.card.choose s : ℝ) * (1 - (1 - exp (-1)) * (B.card / (V.card : ℝ)))^s := by
  let q : ℝ := (V \ B).card / (V.card : ℝ)
  have eq : 1 - (1 - exp (-1)) * (B.card / (V.card : ℝ)) = exp (-1) * ((exp 1 - 1) * q + 1) := by
    unfold q
    rw [card_sdiff_of_subset hb, Nat.cast_sub (card_le_card hb), exp_neg]
    have hv' : (0 : ℝ) < V.card := by exact_mod_cast hv
    have he := exp_pos 1
    field_simp
    ring
  rw [eq, mul_pow, mul_left_comm, add_pow]
  trans ∑ A ∈ V.powersetCard s, exp (-1)^s *
      ∑ j ∈ range (s+1), (exp 1 - 1)^j * ((A \ B).card.choose j : ℝ)
  · exact le_of_eq (sum_congr rfl fun A hA => nonhit_expansion A B (mem_powersetCard.mp hA).2)
  rw [← mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_sum]
  have he : 0 ≤ exp 1 - 1 := sub_nonneg.mpr (one_le_exp (by norm_num))
  refine (mul_le_mul_of_nonneg_left (nonhit_bound V B (Nat.le_of_lt_succ (mem_range.mp hj)))
    (pow_nonneg he j)).trans_eq ?_
  rw [mul_pow (exp 1 - 1)]
  unfold q
  ring

private theorem hit_exp (hb : B ⊆ V) (hv : 0 < V.card) (s : ℕ) :
    (∑ A ∈ V.powersetCard s, exp (-((A ∩ B).card : ℝ))) ≤
      (V.card.choose s : ℝ) * exp (-(1-exp (-1)) * (s * (B.card / (V.card : ℝ)))) := by
  refine (hit_moment hb hv s).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let q := B.card / (V.card : ℝ)
  have hq : q ≤ 1 := (div_le_one (by exact_mod_cast hv : (0 : ℝ) < V.card)).mpr
    (by exact_mod_cast card_le_card hb)
  have hx : 0 ≤ 1 - (1 - exp (-1)) * q := by
    have : 0 ≤ q := by unfold q; positivity
    nlinarith [mul_nonneg (exp_pos (-1)).le this]
  rw [show -(1-exp (-1)) * (s * q) = s * (-(1-exp (-1))*q) by ring, exp_nat_mul]
  apply pow_le_pow_left₀ hx
  exact le_trans (by exact le_of_eq (by ring)) (add_one_le_exp (-(1-exp (-1))*q))

variable {k : ℕ}

noncomputable def rowSamples (V P : Fin (n*2^k) → Finset (Fin n)) (e : Fin (n*2^k) → ℕ) :
    Finset (Sample n k) :=
  univ.filter fun ω => ∀ i, RowEvent (V i) (P i) (e i) (ω i)

noncomputable def hitTotal (V B : Fin (n*2^k) → Finset (Fin n)) (ω : Sample n k) : ℝ :=
  ∑ i, ((((ω i).1.val ∩ V i) ∩ B i).card : ℝ)

/-- The product count also handles zero-probability descriptions. -/
theorem rowSamples_card (V P : Fin (n*2^k) → Finset (Fin n)) (e : Fin (n*2^k) → ℕ)
    (he : ∀ i, e i ≤ k) :
    ((rowSamples V P e).card : ℝ) =
      ∏ i, ((P i \ V i).card.choose (e i) * (2 : ℝ)^k) * (V i).card.choose (k-e i) := by
  simpa [rowSamples] using conditional_product V P e he (fun _ _ => 1)

/-- Markov's inequality in counting form. For positive conditioning counts divide
    by the number of row samples. All tests of the same draw share a single B i. -/
theorem conditional_hits (V P B : Fin (n*2^k) → Finset (Fin n)) (e : Fin (n*2^k) → ℕ)
    (he : ∀ i, e i ≤ k) (hb : ∀ i, B i ⊆ V i) (hv : ∀ i, 0 < (V i).card) (u : ℝ) :
    (((rowSamples V P e).filter (fun ω => hitTotal V B ω ≤ u)).card : ℝ) ≤
      (rowSamples V P e).card * exp (u - (1-exp (-1)) *
        ∑ i, (↑(k-e i : ℕ) : ℝ) * ((B i).card / ((V i).card : ℝ))) := by
  let μ := ∑ i, (↑(k-e i : ℕ) : ℝ) * ((B i).card / ((V i).card : ℝ))
  have hmgf : (∑ ω ∈ rowSamples V P e, exp (-hitTotal V B ω)) ≤
      (rowSamples V P e).card * exp (-(1-exp (-1)) * μ) := by
    have hprod := conditional_product V P e he (fun i A => exp (-((A ∩ B i).card : ℝ)))
    simp only [hitTotal, ← sum_neg_distrib, exp_sum]
    unfold rowSamples
    rw [hprod, ← rowSamples, rowSamples_card V P e he]
    unfold μ
    rw [mul_sum, exp_sum, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => (exp_pos _).le)) ?_
    intro i _
    rw [mul_assoc ((P i \ V i).card.choose (e i) * (2 : ℝ)^k)]
    exact mul_le_mul_of_nonneg_left (hit_exp (hb i) (hv i) _) (by positivity)
  let A := (rowSamples V P e).filter (fun ω => hitTotal V B ω ≤ u)
  apply le_of_mul_le_mul_right _ (exp_pos (-u))
  calc
    _ = ∑ _ω ∈ A, exp (-u) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ A, exp (-hitTotal V B ω) :=
      sum_le_sum fun _ h => exp_le_exp.mpr (neg_le_neg (mem_filter.mp h).2)
    _ ≤ ∑ ω ∈ rowSamples V P e, exp (-hitTotal V B ω) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le)
    _ ≤ _ := hmgf.trans_eq (by rw [mul_assoc, ← exp_add]; unfold μ; congr 2; ring)

end ProofComplexity
