module

public import ProofComplexity.Moment
public import Mathlib.Data.Nat.Choose.Bounds

/-! Round 13, (4.2). A fixed vector of exact outside counts and permitted pools. -/

@[expose] public section
namespace ProofComplexity
open Finset Real
open scoped Classical

variable {n k : ℕ}

/-- Expose k-e inside variables first, then e from the remaining population.
    The outside pool of size S is disjoint from the inside set of size u. -/
private theorem support_price {u S e : ℕ} (hn : 0 < n) (he : e ≤ k)
    (hs : u + S ≤ n) (hu : n^2 ≤ 3 * u * (n-k)) :
    (u.choose (k-e) : ℝ) * S.choose e ≤
      n.choose k * ((u : ℝ)/n)^k * (max 1 (3 * (k : ℝ) * S / n))^e := by
  by_cases hi : u < k-e
  · rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, zero_mul]
    positivity
  have ht : n^2 ≤ 3 * u * (n-(k-e)) :=
    hu.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.sub_le k e) n))
  have hd : 0 < n-(k-e) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at ht
    exact (not_lt_of_ge ht) (by positivity)
  have ratio : (k : ℝ) * (S / (↑(n-(k-e) : ℕ) : ℝ)) ≤
      ((u : ℝ)/n) * max 1 (3 * (k : ℝ) * S / n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    have ht' : (n : ℝ)^2 ≤ 3 * u * (↑(n-(k-e) : ℕ) : ℝ) := by exact_mod_cast ht
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left ht' (show 0 ≤ (k : ℝ) * S by positivity)]
  have split : (n.choose (k-e) : ℝ) * (n-(k-e)).choose e = n.choose k * (k.choose e : ℝ) := by
    have h := Nat.choose_mul (n := n) (Nat.sub_le k e)
    rw [Nat.sub_sub_self he, Nat.choose_symm he] at h
    exact_mod_cast h.symm
  have hc : (k.choose e : ℝ) ≤ (k : ℝ)^e := by exact_mod_cast Nat.choose_le_pow k e
  refine (mul_le_mul (choose_frac_le (k-e) (show u ≤ n by omega))
    (choose_frac_le e (show S ≤ n-(k-e) by omega)) (by positivity) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, split]
  calc
    _ ≤ ((n.choose k : ℝ) * (k : ℝ)^e) *
        (((u : ℝ)/n)^(k-e) * (S / (↑(n-(k-e) : ℕ) : ℝ))^e) := by
      gcongr
    _ = (n.choose k : ℝ) * ((u : ℝ)/n)^(k-e) *
        ((k : ℝ) * (S / (↑(n-(k-e) : ℕ) : ℝ)))^e := by rw [mul_pow]; ring
    _ ≤ (n.choose k : ℝ) * ((u : ℝ)/n)^(k-e) *
        (((u : ℝ)/n) * max 1 (3 * (k : ℝ) * S / n))^e := by gcongr
    _ = _ := by rw [mul_pow, ← mul_assoc, mul_assoc _ (_ ^ (k-e)), ← pow_add, Nat.sub_add_cancel he]

/-- All indexed draws, including signs. Overlap of a pool with its inside set is free. -/
theorem rowSamples_price (V P : Fin (n*2^k) → Finset (Fin n)) (e : Fin (n*2^k) → ℕ)
    (hn : 0 < n) (_hkn : k ≤ n) (he : ∀ i, e i ≤ k)
    (hu : ∀ i, n^2 ≤ 3 * (V i).card * (n-k)) :
    ((rowSamples V P e).card : ℝ) ≤ Fintype.card (Sample n k) *
      (∏ i, ((V i).card / (n : ℝ))^k) *
      (∏ i, (max 1 (3 * (k : ℝ) * (P i \ V i).card / n))^(e i)) := by
  have hc : (Fintype.card (Sample n k) : ℝ) =
      ∏ _i : Fin (n*2^k), (n.choose k : ℝ) * 2^k := by rw [card_sample]; simp
  rw [rowSamples_card V P e he, hc, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  have hs : (V i).card + (P i \ V i).card ≤ n := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_right]
    simpa using card_le_univ (V i ∪ (P i \ V i))
  convert mul_le_mul_of_nonneg_right (support_price hn (he i) hs (hu i))
    (show 0 ≤ (2 : ℝ)^k by positivity) using 1 <;> ring

/-- Unrestricted pools, retaining the coefficient of log k in the exception cost. -/
theorem rowSamples_price_unrestricted {L : ℕ}
    (V P : Fin (n*2^k) → Finset (Fin n)) (e : Fin (n*2^k) → ℕ)
    (hn : 0 < n) (hkn : k ≤ n) (he : ∀ i, e i ≤ k)
    (hu : ∀ i, n^2 ≤ 3 * (V i).card * (n-k)) (hk : 0 < k) (hs : ∑ i, e i ≤ 840*L) :
    ((rowSamples V P e).card : ℝ) ≤ Fintype.card (Sample n k) *
      (∏ i, ((V i).card / (n : ℝ))^k) * exp ((log k + 2) * (840 * L)) := by
  refine (rowSamples_price V P e hn hkn he hu).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)))
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 ≤ log k + 2 := add_nonneg (log_nonneg hk') (by norm_num)
  calc
    _ ≤ ∏ i, exp ((e i : ℝ) * (log k + 2)) := by
      refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      rw [exp_nat_mul]
      refine pow_le_pow_left₀ (by positivity) (max_le (one_le_exp hp) ?_) _
      rw [exp_add, exp_log (by positivity)]
      have hi : ((P i \ V i).card : ℝ) ≤ n := by
        exact_mod_cast (show (P i \ V i).card ≤ n by simpa using card_le_univ (P i \ V i))
      calc
        _ ≤ 3 * (k : ℝ) := (div_le_iff₀ (by positivity)).mpr (by gcongr)
        _ ≤ _ := by rw [mul_comm]; gcongr; linarith [add_one_le_exp 2]
    _ ≤ _ := by
      rw [← exp_sum, ← sum_mul, ← Nat.cast_sum, mul_comm _ (840 * (L : ℝ))]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hp)

end ProofComplexity
