module
public import ProofComplexity.InitialCost

/-! The first (unrestricted outside pool) ordered count, Round 8. -/
@[expose] public section
namespace ProofComplexity
open Finset Real Filter Topology Records
open scoped Classical
universe u
variable {n k L d t h : ℕ}

theorem ordered_bound (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n) (hh : 0 < h)
    (ht : (t : ℤ) = ⌊(n : ℝ)/2 - d⌋) (hhk : (n : ℝ)/k ≤ h)
    (hu : n^2 ≤ 3*d*(n-k)) (htL : t ≤ L) (room : d+t ≤ n) :
    prob (fun ω : Sample n k => LeanMedium (formula ω) L d) ≤
      exp (Records.exponent n k L d t h + (log k+2)*(840*(L:ℝ))) := by
  let S := initial n k L d t h
  let rows (u : Initial n k) := rowSamples u.1 (fun _ => univ) u.2
  have hs : (univ.filter (fun ω : Sample n k => LeanMedium (formula ω) L d)) ⊆
      S.biUnion rows := by
    intro ω hw
    obtain ⟨B,_,_,_,T,hd,_,idx,pos,a,e,V,r⟩ :=
      lean_medium_records hn hh htL room (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨(V,e), mem_initial.mpr ⟨ω,B,T,idx,pos,a,hd,r⟩,
      r.sample _ (fun _ _ => subset_univ _)⟩
  have hp : (0:ℝ) < Fintype.card (Sample n k) := by
    rw [card_sample]
    have := Nat.choose_pos hkn
    positivity
  unfold prob
  rw [Fintype.card_subtype, div_le_iff₀ hp, mul_comm (exp _)]
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  by_cases hS : S.Nonempty
  · obtain ⟨u,hu',hmax⟩ := exists_max_image S (fun u => (rows u).card) hS
    obtain ⟨ω,B,T,idx,pos,a,hd,r⟩ := mem_initial.mp hu'
    have hprice := r.price hn hk hkn hh hd hu
    have hcost := r.weighted hn hk hh hd ht hhk (card_initial hh (n := n) (k := k) (L := L) (d := d) (t := t))
    have hsum := sum_le_card_nsmul S (fun v => (rows v).card) (rows u).card hmax
    rw [smul_eq_mul] at hsum
    refine (Nat.cast_le.mpr hsum).trans ?_
    rw [Nat.cast_mul, exp_add, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hprice (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcost (exp_pos _).le
  · rw [not_nonempty_iff_eq_empty.mp hS, sum_empty, Nat.cast_zero]
    positivity

theorem eight_medium (hk : 0 < k) (hkn : 10*k ≤ n)
    (hz : 1000000000000 ≤ sqrt k) (hp : 30 ≤ log k) :
    prob (fun ω : Sample n k =>
      LeanMedium (formula ω) (witnessLimit n k) ⌊eightCut n k⌋₊) ≤ exp (-sqrt n) := by
  obtain ⟨_, hu, hr, _, ht, room, hh, _⟩ :=
    ordered_parameters hk hkn hz hp (show 0 ≤ 999*log k by linarith) le_rfl
  exact (ordered_bound (by omega) hk (by omega) hh (Int.natCast_floor_eq_floor hr)
    (Nat.le_ceil _) hu ht room).trans (exp_le_exp.mpr (eight_saving hk hkn hz hp))

theorem ordered_transfer (cut : ℕ → ℕ → ℝ)
    (bound : ∀ n k : ℕ, 0 < k → 10*k ≤ n → 1000000000000 ≤ sqrt k → 30 ≤ log k →
      witnessLimit n k ≤ n/4 → cut n k ≤ n ∧
      prob (fun ω : Sample n k => LeanMedium (formula ω) (witnessLimit n k) ⌊cut n k⌋₊) ≤
        exp (-sqrt n)) : HighDegree.{u} cut := by
  intro w hw
  let L := fun n => witnessLimit n (w n)
  let E := fun n => (Success.{u} (cut n (w n)) : Sample n (w n) → Prop)
  have hs := sat_prob_tendsto_zero w (hw.eventually_valid.mono fun _ h => h.2)
  have hh := hall_prob_tendsto_zero w L hw hw.witnessLimit_le
  have he : Tendsto (fun n : ℕ => exp (-sqrt n)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hsum := hs.add (hh.add he)
  simp only [zero_add] at hsum
  have hz : Tendsto (fun n => prob (fun ω => ¬ E n ω)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => prob_nonneg _) ?_ hsum
    filter_upwards [hw.scales, hw.witnessLimit_le] with n hn hsize
    obtain ⟨hk,hkn,hz,hp⟩ := hn
    have hn' : 0 < n := by omega
    have hL : 1 ≤ L n := Nat.ceil_pos.mpr (div_pos (by positivity)
      (sqrt_pos_of_pos (by exact_mod_cast hk)))
    obtain ⟨hx, hb⟩ := bound n (w n) hk hkn hz hp hsize
    refine le_trans ?_ (add_le_add (le_refl _) (add_le_add (le_refl _) hb))
    refine le_trans ?_ (add_le_add (le_refl _) (prob_union _ _))
    refine le_trans ?_ (prob_union _ _)
    apply prob_mono
    intro ω h
    by_contra! good
    exact h (success_of_exclusions hL hx good.1 good.2.1 good.2.2)
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub hz
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hw.eventually_valid] with n hn
  simp only [prob_compl hn.2, sub_sub_cancel, E]

/-- The 1000 ln k correction holds on one common event over all fields. -/
theorem round_eight : HighDegree.{u} eightCut := by
  apply ordered_transfer
  intro n k hk hkn hz hp _
  exact ⟨claim_le _ (by linarith) n k hk, eight_medium hk hkn hz hp⟩

end ProofComplexity
