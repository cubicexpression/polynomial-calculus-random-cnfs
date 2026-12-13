module
public import ProofComplexity.Endpoints
public import ProofComplexity.Price
public import ProofComplexity.Scales

/-! Price of a main description before any switch tests. -/
@[expose] public section
namespace ProofComplexity.Records
open Finset Real
open scoped Classical
variable {n k L d t h : ℕ} {ω : Sample n k} {B : Finset (Clause (Fin n))}
  {T : Finset (Fin n)} {idx : ℕ → Index n k} {pos : ℕ → Fin n}
  {a e : Index n k → ℕ} {V : Index n k → Finset (Fin n)}

noncomputable def exponent (n k L d t h : ℕ) : ℝ :=
  n * log 2 + (840*(L:ℝ)+t)*log 2 +
    (2*((t:ℝ)+h)*(1+log k) - k*((n:ℝ)/2-d)^2/n + k/(n:ℝ)*(1+(t:ℝ)*h))

noncomputable def weight (k : ℕ) (V : Index n k → Finset (Fin n)) : ℝ :=
  Fintype.card (Sample n k) * (∏ j, ((V j).card / (n:ℝ))^k)

theorem Description.price (r : Description ω B T L t h idx pos a e V)
    (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n) (hh : 0 < h)
    (hd : T.card = d) (hu : n^2 ≤ 3*d*(n-k)) :
    ((rowSamples V (fun _ => univ) e).card:ℝ) ≤
      weight k V * exp ((log k+2)*(840*(L:ℝ))) := by
  have hV (i : Index n k) : d ≤ (V i).card := by
    by_cases hi : i ∈ pref idx t
    · rw [(r.endpoint_bounds hh hi).2.2, hd]
      omega
    · rw [r.unused i hi, card_univ, Fintype.card_fin, ← hd]
      simpa using card_le_univ T
  refine rowSamples_price_unrestricted V _ e hn hkn r.count_le
    (fun i => hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (hV i)))) hk ?_
  rw [← sum_subset (subset_univ (pref idx t)) (fun i _ hi => by simp [r.count, r.unused i hi])]
  exact r.linear

theorem Description.weighted (r : Description ω B T L t h idx pos a e V)
    (hn : 0 < n) (hk : 0 < k) (hh : 0 < h) (hd : T.card = d)
    (ht : (t : ℤ) = ⌊(n : ℝ)/2 - d⌋) (hhk : (n : ℝ)/k ≤ h) {m : ℕ}
    (hm : m ≤ 2^n * 2^(840*L+t) * ∏ i ∈ range ((t+h-1)/h),
      n.choose (min h (t-i*h)) * (n*2^k).choose (min h (t-i*h))) :
    (m:ℝ) * weight k V ≤ Fintype.card (Sample n k) * exp (exponent n k L d t h) := by
  let A := ∏ i ∈ range ((t+h-1)/h), (n.choose (min h (t-i*h)) : ℝ) *
    ((n*2^k).choose (min h (t-i*h)) : ℝ)
  have hA : (m:ℝ) ≤ (2:ℝ)^n * 2^(840*L+t) * A := by
    unfold A
    exact_mod_cast hm
  unfold weight
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right hA (prod_nonneg fun _ _ => by positivity)).trans ?_
  rw [mul_assoc, exponent, exp_add, exp_add, exp_nat_mul, exp_log (by norm_num)]
  have hex : exp ((840*(L:ℝ)+t)*log 2) = (2:ℝ)^(840*L+t) := by
    rw [show 840*(L:ℝ)+t = ↑(840*L+t : ℕ) by push_cast; rfl,
      exp_nat_mul, exp_log (by norm_num)]
  rw [hex]
  exact mul_le_mul_of_nonneg_left (r.endpoint_cost hn hk hh hd ht hhk) (by positivity)

end ProofComplexity.Records
