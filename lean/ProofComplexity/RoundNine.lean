module
public import ProofComplexity.RoundEight
public import ProofComplexity.AllOutside
public import ProofComplexity.SmallPool

/-! The numerical assertion of Round 9 by the all-outside set argument
    in the original review paragraph. This does not use the switch conjecture. -/
@[expose] public section
namespace ProofComplexity
open Finset Real Filter Topology Records
open scoped Classical
universe u
variable {n k L d t h : ℕ}

noncomputable def nineCut (n k : ℕ) := claimCut (499 * log k) n k

theorem all_outside_bound (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n) (hh : 0 < h)
    (ht : (t : ℤ) = ⌊(n : ℝ)/2 - d⌋) (hhk : (n : ℝ)/k ≤ h)
    (hu : n^2 ≤ 3*d*(n-k)) (htL : t ≤ L) (room : d+t ≤ n) (hsize : 2*L ≤ n)
    (hlo : (n:ℝ)/sqrt k ≤ L) (hhi : (L:ℝ) ≤ 11/10*((n:ℝ)/sqrt k)) :
    prob (fun ω : Sample n k => LeanMedium (formula ω) L d) ≤
      exp (Records.exponent n k L d t h +
        ((log k/2+3)*(840*(L:ℝ)) + (2*(L:ℝ))*(1+log k/2))) := by
  let S := initial n k L d t h
  let U := (univ : Finset (Fin n)).powersetCard (2*L)
  let rows (z : Initial n k × Finset (Fin n)) :=
    rowSamples z.1.1 (fun _ => z.2) z.1.2
  have hs : (univ.filter (fun ω : Sample n k => LeanMedium (formula ω) L d)) ⊆
      (S ×ˢ U).biUnion rows := by
    intro ω hw
    obtain ⟨u,hu',P,hP,hr⟩ := lean_medium_all_outside hn hh htL room hsize (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨(u,P), mem_product.mpr ⟨hu',hP⟩, hr⟩
  have hp : (0:ℝ) < Fintype.card (Sample n k) := by
    rw [card_sample]
    have := Nat.choose_pos hkn
    positivity
  unfold prob
  rw [Fintype.card_subtype, div_le_iff₀ hp, mul_comm (exp _)]
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  by_cases hS : (S ×ˢ U).Nonempty
  · obtain ⟨⟨u,P⟩,hz,hmax⟩ := exists_max_image (S ×ˢ U) (fun z => (rows z).card) hS
    obtain ⟨hu',hP⟩ := mem_product.mp hz
    obtain ⟨ω,B,T,idx,pos,a,hd,r⟩ := mem_initial.mp hu'
    have hV (i : Index n k) : d ≤ (u.1 i).card := by
      by_cases hi : i ∈ pref idx t
      · rw [(r.endpoint_bounds hh hi).2.2, hd]
        omega
      · rw [r.unused i hi, card_univ, Fintype.card_fin, ← hd]
        simpa using card_le_univ T
    have he : ∑ i, u.2 i ≤ 840*L := by
      rw [← sum_subset (subset_univ (pref idx t)) (fun i _ hi => by rw [r.count i, r.unused i hi]; simp)]
      exact r.linear
    have price : ((rows (u,P)).card:ℝ) ≤ weight k u.1 * exp ((log k/2+3)*(840*(L:ℝ))) :=
      rowSamples_small_price u.1 P u.2 hn hkn r.count_le
        (fun i => hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (hV i))))
        hk he (mem_powersetCard.mp hP).2.le hhi
    have cost : (S.card:ℝ) * weight k u.1 ≤ Fintype.card (Sample n k) *
        exp (Records.exponent n k L d t h) :=
      r.weighted hn hk hh hd ht hhk (card_initial hh)
    have hpool : (U.card:ℝ) ≤ exp ((2*(L:ℝ))*(1+log k/2)) := by
      rw [show U.card = n.choose (2*L) by simp [U]]
      exact choose_small_pool_price hk hkn hlo
    have hsum := sum_le_card_nsmul (S ×ˢ U) (fun v => (rows v).card) (rows (u,P)).card hmax
    rw [smul_eq_mul, card_product] at hsum
    refine (Nat.cast_le.mpr hsum).trans ?_
    rw [Nat.cast_mul, Nat.cast_mul, mul_right_comm, exp_add, exp_add,
      ← mul_assoc, ← mul_assoc]
    apply mul_le_mul _ hpool (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left price (Nat.cast_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right cost (exp_pos _).le)
  · rw [not_nonempty_iff_eq_empty.mp hS, sum_empty, Nat.cast_zero]
    positivity

theorem nine_medium (hk : 0 < k) (hkn : 10*k ≤ n)
    (hz : 1000000000000 ≤ sqrt k) (hp : 30 ≤ log k) (hsize : witnessLimit n k ≤ n/4) :
    prob (fun ω : Sample n k =>
      LeanMedium (formula ω) (witnessLimit n k) ⌊nineCut n k⌋₊) ≤ exp (-sqrt n) := by
  have hc : 0 < 499*log k := by linarith
  have hc' : 499*log k ≤ 999*log k := by linarith
  obtain ⟨_, hu, hr, _, ht, room, hh, _, _, _, hL⟩ :=
    ordered_parameters hk hkn hz hp hc.le hc'
  refine (all_outside_bound (by omega) hk (by omega) hh (Int.natCast_floor_eq_floor hr)
    (Nat.le_ceil _) hu ht room (by omega) (Nat.le_ceil _) hL).trans (exp_le_exp.mpr ?_)
  refine ordered_saving hk hkn hz hp hc hc' ?_
  let W := (n:ℝ)/sqrt k
  have hw : 0 ≤ W := by unfold W; positivity
  have hl : (witnessLimit n k:ℝ) ≤ 11/10 * W := hL
  have hl' := mul_le_mul_of_nonneg_left hl (show 0 ≤ log k by linarith)
  have ha := mul_le_mul_of_nonneg_right alpha_bounds.1
    (show 0 ≤ W * log k from mul_nonneg hw (by linarith))
  change _ ≤ _ * W
  linarith only [hl,hl',ha,mul_le_mul_of_nonneg_left hp hw,hw]

theorem round_nine : HighDegree.{u} nineCut := by
  apply ordered_transfer
  intro n k hk hkn hz hp hL
  exact ⟨claim_le _ (by linarith) n k hk, nine_medium hk hkn hz hp hL⟩

end ProofComplexity
