module
public import ProofComplexity.Regime
public import ProofComplexity.FirstLayer

/-! From the uniform cut estimate to the simultaneous Round 13 conclusion. -/

@[expose] public section
namespace ProofComplexity.Records
open Finset Real Filter Topology
open scoped Classical
universe u
variable {n k L t d h : ℕ} {B X C : ℝ}

/-- Every selected draw is active initially. Unselected draws have exact
    exception count zero and therefore incur no cost. -/
private theorem root_saved {u : Entry n k} (v : u.Valid L d t h) (hh : 0 < h)
    (hn : d+t < n) (ha : u.A = rowsAt u.T.card u.V t) :
    u.saved = weight k u.V := by
  obtain ⟨ω,F,idx,pos,a,hd,r⟩ := mem_detailed.mp v.1
  change Description ω F u.T L t h idx pos a u.e u.V at r
  have hA := ha.trans (r.recover_rows hh (hd ▸ hn) le_rfl (.inl rfl))
  unfold Entry.saved
  rw [prod_eq_one, mul_one]
  intro j hj
  rw [hA] at hj
  have he : u.e j = 0 := by simp [r.count j, r.unused j (mem_sdiff.mp hj).2]
  simp [Entry.factor, he]

/-- The full sum over the predetermined roots and every compatible history.
    The bound has one constant overhead independent of the degree correction C. -/
theorem medium_of_cut (hB : 1000000 ≤ B) (hX : 10 ≤ X) (cut : CutEstimate B X)
    (hc : 0 < C) (hkn : 10*k ≤ n) (hz : 1000000000000 ≤ sqrt k) (hp : 30 ≤ log k)
    (hc' : C ≤ log k) (hx : X ≤ log k)
    (g : Regime n k (witnessLimit n k) ⌊claimCut C n k⌋₊
      ⌊(n:ℝ)/2 - ⌊claimCut C n k⌋₊⌋₊ ⌈(n:ℝ)/k⌉₊ ((n:ℝ)/sqrt k)) :
    prob (fun ω : Sample n k => LeanMedium (formula ω) (witnessLimit n k) ⌊claimCut C n k⌋₊) ≤
      exp (entropyE C n k + (1135+B*(2*X+3))*((n:ℝ)/sqrt k)) := by
  let d := ⌊claimCut C n k⌋₊
  let t := ⌊(n:ℝ)/2 - d⌋₊
  let h := ⌈(n:ℝ)/k⌉₊
  let L := witnessLimit n k
  let W := (n:ℝ)/sqrt k
  let S := detailed n k L d t h
  let f := S.equivFin.symm
  let D := firstLayer n k C
  let root (j : Fin S.card) : Entry n k :=
    ⟨(f j).val.2, (f j).val.1.1, (f j).val.1.2,
      rowsAt (f j).val.2.card (f j).val.1.1 t, fun _ => univ⟩
  let live (j : Fin S.card) := (root j).live L t h
  obtain ⟨start, base, _⟩ := first_layer g.hk hkn hz hp hc hc' (le_refl 1135)
  have cover : (univ.filter fun ω : Sample n k => LeanMedium (formula ω) L d) ⊆
      univ.biUnion live := by
    intro ω hω
    obtain ⟨j, ⟨F, hF, hl, hu, lean, idx, pos, a, r⟩, hs⟩ := start ω (mem_filter.mp hω).2
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr
      ⟨hs, F, idx, pos, hF, hl, hu, lean, a, r⟩⟩
  obtain ⟨hh, hn⟩ := g.pos
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (log k/X) (by norm_num : (1:ℝ) < 2)
  have ht : log k < 2^m * X := (div_lt_iff₀ (by linarith : 0 < X)).mp hm
  have hw : 0 ≤ W := by unfold W; positivity
  have bound (j : Fin S.card) (_ : j ∈ univ) :
      ((live j).card:ℝ) ≤ D.weight j * exp (B*W*(2*X+3)) := by
    have v : (root j).Valid L d t h := ⟨(f j).property, Subset.refl _⟩
    have cost := Entry.Valid.tree g hX cut hB m ht hx le_rfl v
      (first := True) (fun _ => rfl) (fun h => (h trivial).elim)
    rw [root_saved v hh hn rfl, ite_true] at cost
    refine cost.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (D.nonneg j))
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) hw)
    linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 10) (by linarith : 0 ≤ log k)]
  have hcount := (sum_le_sum bound).trans_eq
    (sum_mul univ D.weight (exp (B*W*(2*X+3)))).symm
  rw [← Nat.cast_sum] at hcount
  have hp' : (0:ℝ) < Fintype.card (Sample n k) := by
    rw [card_sample]
    have := Nat.choose_pos g.hn
    positivity
  unfold prob
  rw [Fintype.card_subtype, div_le_iff₀ hp', mul_comm (exp _)]
  refine (Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le)).trans
    (hcount.trans ((mul_le_mul_of_nonneg_right base (exp_pos _).le).trans_eq ?_))
  rw [mul_assoc, ← exp_add]
  unfold Iteration.size Iteration.window W
  congr 2
  ring

/-- Fix the degree correction before quantifying over any width sequence. -/
theorem round13_of_cut (hB : 1000000 ≤ B) (hX : 10 ≤ X) (cut : CutEstimate B X) :
    Round13.{u} := by
  let K := 1135+B*(2*X+3)
  let C := (K+1)/(2*sqrt (log 2))
  have hK : 0 < K := by
    have : 0 < B := by linarith
    have : 0 < X := by linarith
    unfold K
    positivity
  have ha := sqrt_pos_of_pos (log_pos (by norm_num : (1:ℝ) < 2))
  have hc : 0 < C := by unfold C; positivity
  have gap : K+1 ≤ 2*sqrt (log 2)*C := (div_le_iff₀' (by positivity)).mp le_rfl
  refine ⟨C, hc, claim_transfer hc ?_ (fun w hw =>
    hall_prob_tendsto_zero _ _ hw hw.witnessLimit_le)⟩
  intro w hw
  have he : Tendsto (fun n : ℕ => exp (-sqrt n)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun _ => prob_nonneg _) ?_ he
  filter_upwards [eventual_regime (X := X) hc hw] with n hs
  obtain ⟨hkn,hz,hp,hc',hx,g⟩ := hs
  let k := w n
  have hk : 0 < k := g.hk
  have hn : 0 < n := hk.trans_le g.hn
  have hW : sqrt n ≤ (n:ℝ)/sqrt k := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by exact_mod_cast g.hn)) (sqrt_nonneg _)).trans_eq
      (mul_self_sqrt (by positivity))
  refine (medium_of_cut hB hX cut hc hkn hz hp hc' hx g).trans (exp_le_exp.mpr ?_)
  change entropyE C n k + K*((n:ℝ)/sqrt k) ≤ -sqrt n
  linarith only [hW, entropyE_le hc hn hk, show 0 ≤ (log k+C)^2*n/k by positivity,
    mul_le_mul_of_nonneg_right gap (show 0 ≤ (n:ℝ)/sqrt k by positivity)]

end ProofComplexity.Records
