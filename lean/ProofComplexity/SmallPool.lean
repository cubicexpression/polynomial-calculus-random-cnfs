module

public import ProofComplexity.Price
public import ProofComplexity.Incidence

/-! Round 9 review. List all outside variables in one common pool. -/

@[expose] public section
namespace ProofComplexity
open Finset Real
open scoped Classical

variable {n k L : ℕ}

/-- A common pool of at most twice the witness limit costs at most
    half a log k plus three per exception. -/
theorem rowSamples_small_price
    (V : Fin (n*2^k) → Finset (Fin n)) (P : Finset (Fin n)) (e : Fin (n*2^k) → ℕ)
    (hn : 0 < n) (hkn : k ≤ n) (he : ∀ i, e i ≤ k)
    (hu : ∀ i, n^2 ≤ 3 * (V i).card * (n-k)) (hk : 0 < k) (hs : ∑ i, e i ≤ 840*L)
    (hP : P.card ≤ 2*L) (hL : (L : ℝ) ≤ 11/10 * ((n : ℝ)/sqrt k)) :
    ((rowSamples V (fun _ => P) e).card : ℝ) ≤ Fintype.card (Sample n k) *
      (∏ i, ((V i).card / (n : ℝ))^k) * exp ((log k / 2 + 3) * (840 * L)) := by
  refine (rowSamples_price V (fun _ => P) e hn hkn he hu).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)))
  have hl := log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)
  have hp : 0 ≤ log k / 2 + 3 := by positivity
  have h3 : 33/5 ≤ exp 3 := by
    have h := pow_le_pow_left₀ (by norm_num) (add_one_le_exp 1) 3
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith
  calc
    _ ≤ ∏ i, exp ((e i : ℝ) * (log k / 2 + 3)) := by
      refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      rw [exp_nat_mul]
      refine pow_le_pow_left₀ (by positivity) (max_le (one_le_exp hp) ?_) _
      rw [exp_add, ← log_sqrt (Nat.cast_nonneg k), exp_log (by positivity)]
      have hi : ((P \ V i).card : ℝ) ≤ 2 * L := by
        exact_mod_cast (card_le_card (sdiff_subset (s := P) (t := V i))).trans hP
      calc
        _ ≤ 3 * (k : ℝ) * (2 * (11/10 * ((n : ℝ)/sqrt k))) / n := by
          gcongr
          exact hi.trans (by gcongr)
        _ = sqrt k * (33/5) := by
          field_simp
          rw [sq_sqrt (by positivity)]
          ring
        _ ≤ _ := by gcongr
    _ ≤ _ := by
      rw [← exp_sum, ← sum_mul, ← Nat.cast_sum, mul_comm _ (840 * (L : ℝ))]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hp)

/-- Cost of choosing the enlarged pool once, independent of the number of rows. -/
theorem choose_small_pool_price (hk : 0 < k) (hkn : k ≤ n)
    (hlo : (n : ℝ) / sqrt k ≤ L) :
    (n.choose (2*L) : ℝ) ≤ exp ((2 * (L : ℝ)) * (1 + log k / 2)) := by
  have hn := hk.trans_le hkn
  have hL : 0 < L := by exact_mod_cast (show (0 : ℝ) < L from lt_of_lt_of_le (by positivity) hlo)
  have hr : (n : ℝ) / ↑(2*L : ℕ) ≤ sqrt k := by
    rw [div_le_iff₀ (by positivity), Nat.cast_mul, Nat.cast_ofNat]
    have h := (div_le_iff₀ (by positivity)).mp hlo
    nlinarith
  refine (choose_exp_le (show 0 < 2 * L by positivity)).trans ?_
  rw [show 2 * (L : ℝ) = ↑(2*L : ℕ) by push_cast; rfl, exp_nat_mul, exp_add,
    ← log_sqrt (Nat.cast_nonneg k), exp_log (by positivity), mul_div_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hr (by positivity)) _

end ProofComplexity
