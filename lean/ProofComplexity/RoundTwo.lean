module
public import ProofComplexity.Twin
public import ProofComplexity.TwinLimit

@[expose] public section
namespace ProofComplexity
open Filter Topology
universe u

/-- Round 2's unconditional numerical bound for ordinary polynomial calculus. -/
theorem round_two : HighDegree.{u} twinCut := by
  intro w hw
  obtain ⟨params,lim⟩ := twin_limit hw
  let s n := twinSize n (w n)
  let d n := ⌊twinCut n (w n)⌋₊
  have tw : Tendsto (fun n => prob (n := n) (k := w n) (Twin (d n) (s n))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => prob_nonneg _) ?_ lim
    filter_upwards [params,hw.eventually_valid] with n par hn
    exact twin_prob hn.2 par.2.2.2
  have hall := hall_prob_tendsto_zero w s hw (params.mono fun _ h => h.2.1)
  have sat := sat_prob_tendsto_zero w (hw.eventually_valid.mono fun _ h => h.2)
  have bad := sat.add (hall.add tw)
  simp only [zero_add] at bad
  let E (n : ℕ) := (Success.{u} (twinCut n (w n)) : Sample n (w n) → Prop)
  have hz : Tendsto (fun n => prob (fun ω => ¬ E n ω)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => prob_nonneg _) ?_ bad
    filter_upwards [params] with n h
    refine le_trans ?_ (add_le_add (le_refl _) (prob_union _ _))
    refine le_trans ?_ (prob_union _ _)
    apply prob_mono
    intro ω hn
    by_contra! he
    apply hn
    refine ⟨he.1,?_⟩
    intro K inst j hj hp
    have hle : (j : ℝ) ≤ twinCut n (w n) := by simpa using Int.le_floor.mp hj
    exact twin_transfer K h.1 h.2.2.1 h.2.2.2 he.2.1 he.2.2 (hp.weaken (Nat.le_floor hle))
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub hz
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hw.eventually_valid] with n hn
  simp only [prob_compl hn.2, sub_sub_cancel, E]

end ProofComplexity
