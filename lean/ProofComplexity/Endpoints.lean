module

public import ProofComplexity.Batches
public import ProofComplexity.Entropy

/-! The right endpoint contribution in the Round 13 count, before outside factors. -/

@[expose] public section
namespace ProofComplexity.Records
open Finset Real
open scoped Classical

variable {n k L d t h : ℕ}

private theorem batch_prefix (t h m : ℕ) :
    (∑ i ∈ range m, (min h (t-i*h) : ℕ)) = min t (m*h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.succ_mul]
    omega

private theorem endpoint_bound (hn : 0 < n) (hk : 1 ≤ k) (hh : 0 < h)
    (ht : (t : ℤ) = ⌊(n : ℝ)/2 - d⌋) (hhk : (n : ℝ)/k ≤ h) :
    (∏ i ∈ range ((t+h-1)/h), (n.choose (min h (t-i*h)) : ℝ) *
      ((n*2^k).choose (min h (t-i*h)) : ℝ) *
      (((d + min t ((i+1)*h) : ℕ) / (n : ℝ))^k)^(min h (t-i*h))) ≤
    exp (2 * ((t : ℝ)+h) * (1+log k) - k * ((n : ℝ)/2-d)^2 / n +
      (k / (n : ℝ)) * (1 + (t : ℝ)*h)) := by
  let m := (t+h-1)/h
  let q (i : ℕ) := min h (t-i*h)
  have hq (i) (hi : i ∈ range m) : 0 < q i := by
    have := (Nat.lt_div_iff_mul_lt hh).mp (mem_range.mp hi)
    unfold q
    omega
  have hsum : ∑ i ∈ range m, q i = t := by
    rw [show (∑ i ∈ range m, q i) = min t (m*h) from batch_prefix t h m]
    have := Nat.lt_div_mul_add (a := t+h-1) hh
    unfold m
    omega
  have hm : m*h ≤ t+h := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hc := batch_cost (N := n) (Z := k) (h := h) (L := (n : ℝ)/2-d)
    (by positivity) (by exact_mod_cast hk) hhk (fun i => q i) m
    (fun i hi => ⟨by exact_mod_cast hq i hi, by exact_mod_cast min_le_left h (t-i*h)⟩)
    (by rw [← ht]; exact_mod_cast hsum) (by rw [← ht]; exact_mod_cast hm)
  rw [← ht, Int.cast_natCast] at hc
  refine le_trans ?_ (exp_le_exp.mpr hc)
  rw [mul_sum, ← mul_assoc, mul_sum, ← sum_sub_distrib, exp_sum]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
  have hu : (0 : ℝ) ≤ (d + min t ((i+1)*h) : ℕ) := by positivity
  refine (batch_factor (k := k) hn (hq i hi) hu).trans_eq ?_
  rw [← Nat.cast_sum, show (∑ j ∈ range (i+1), q j) = min t ((i+1)*h) from
    batch_prefix t h (i+1), Nat.cast_add]
  congr 1
  ring

variable {B : Finset (Clause (Fin n))} {T : Finset (Fin n)} {ω : Sample n k}
  {idx : ℕ → Index n k} {pos : ℕ → Fin n} {a e : Index n k → ℕ}
  {V : Index n k → Finset (Fin n)}

/-- Only listed draw indices contribute. Each listed factor occurs exactly once,
    at the right endpoint of its batch, even for padded positions. -/
theorem Description.endpoint_prod (r : Description ω B T L t h idx pos a e V)
    (hn : 0 < n) (hh : 0 < h) :
    (∏ j, ((V j).card / (n : ℝ))^k) =
    ∏ i ∈ range ((t+h-1)/h),
      (((T.card + min t ((i+1)*h) : ℕ) / (n : ℝ))^k)^(min h (t-i*h)) := by
  have hu (j) (_ : j ∈ univ) (hj : j ∉ pref idx t) :
      ((V j).card / (n : ℝ))^k = 1 := by
    rw [r.unused j hj, card_univ, Fintype.card_fin, div_self (by positivity), one_pow]
  rw [← prod_subset (subset_univ _) hu, pref, prod_image r.distinct, ← batch_cover hh,
    prod_biUnion (fun _ _ _ _ hij => batch_disjoint t h hij)]
  refine prod_congr rfl fun i _ => ?_
  rw [← card_batch t h i, ← prod_const]
  refine prod_congr rfl fun j hj => ?_
  have hj' := batch_subset t h i hj
  rw [(r.endpoint_bounds hh (mem_image_of_mem idx hj')).2.2, r.endpoint j hj', batch_end hh hj]

/-- The two unordered batch counts times the full inside product. The total
    rounding and endpoint loss is at most k(1+th)/n in the exponent. -/
theorem Description.endpoint_cost (r : Description ω B T L t h idx pos a e V)
    (hn : 0 < n) (hk : 1 ≤ k) (hh : 0 < h) (hd : T.card = d)
    (ht : (t : ℤ) = ⌊(n : ℝ)/2 - d⌋) (hhk : (n : ℝ)/k ≤ h) :
    (∏ i ∈ range ((t+h-1)/h), (n.choose (min h (t-i*h)) : ℝ) *
      ((n*2^k).choose (min h (t-i*h)) : ℝ)) * (∏ j, ((V j).card / (n : ℝ))^k) ≤
    exp (2 * ((t : ℝ)+h) * (1+log k) - k * ((n : ℝ)/2-d)^2 / n +
      (k / (n : ℝ)) * (1 + (t : ℝ)*h)) := by
  rw [r.endpoint_prod hn hh, hd, ← prod_mul_distrib]
  exact endpoint_bound hn hk hh ht hhk

end ProofComplexity.Records
