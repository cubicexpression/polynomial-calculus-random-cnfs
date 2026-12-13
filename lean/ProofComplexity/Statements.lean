module
public import ProofComplexity.Autarky
public import ProofComplexity.Unsat
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace ProofComplexity
open Filter Topology
universe u
variable {n k : ℕ}

/-- Simultaneous event. The field quantifier is inside the predicate on samples.
    The integer floor is signed, including for small n. -/
def Success (x : ℝ) (ω : Sample n k) : Prop :=
  ¬ Sat (formula ω : Set (Clause (Fin n))) ∧
  ∀ (K : Type u) [Field K] (d : ℕ), (d : ℤ) ≤ ⌊x⌋ →
    ¬ PC (inputs K (formula ω : Set (Clause (Fin n)))) d 1

def HighDegree (cut : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ → ℕ, LogWidth k →
    Tendsto (fun n => prob (Success.{u} (cut n (k n)) : Sample n (k n) → Prop)) atTop (𝓝 1)

noncomputable def targetCut (C : ℝ) (n k : ℕ) : ℝ :=
  (n : ℝ)/2 - C*n / (k : ℝ)^((2:ℝ)/3)

noncomputable def claimCut (C : ℝ) (n k : ℕ) : ℝ :=
  (n : ℝ)/2 - Real.sqrt (Real.log 2)*n / Real.sqrt k - (Real.log k + C)*n/k

def Frontier : Prop := ∃ C : ℝ, 0 < C ∧ HighDegree.{u} (targetCut C)
def Round13 : Prop := ∃ C : ℝ, 0 < C ∧ HighDegree.{u} (claimCut C)

noncomputable def witnessLimit (n k : ℕ) := ⌈(n : ℝ) / Real.sqrt k⌉₊

theorem PC.weaken {σ : Type} {K : Type u} [Field K] {P : Set (MvPolynomial σ K)}
    {p : MvPolynomial σ K} {a b : ℕ} (hp : PC P a p) (h : a ≤ b) : PC P b p := by
  induction hp with
  | input hx hd => exact PC.input hx (hd.trans h)
  | boolean i hd => exact PC.boolean i (hd.trans h)
  | linear a b _ _ hd hx hy => exact PC.linear a b hx hy (hd.trans h)
  | mul i _ hd hx => exact PC.mul i hx (hd.trans h)

theorem success_of_exclusions {x : ℝ} {L : ℕ} {ω : Sample n k}
    (hL : 1 ≤ L) (hx : x ≤ n) (hu : ¬ Sat (formula ω : Set (Clause (Fin n))))
    (hh : ¬ HallBad (formula ω) L) (hm : ¬ LeanMedium (formula ω) L ⌊x⌋₊) :
    Success.{u} x ω := by
  refine ⟨hu, ?_⟩
  intro K inst d hd hp
  have hdn : ⌊x⌋₊ ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    simpa using Nat.floor_mono hx
  have hdx : (d : ℝ) ≤ x := by simpa using Int.le_floor.mp hd
  exact no_lean_no_refutation K hL hdn hh hm (hp.weaken (Nat.le_floor hdx))

theorem LogWidth.eventually_valid {w : ℕ → ℕ} (h : LogWidth w) :
    ∀ᶠ m in atTop, 0 < w m ∧ w m ≤ m := by
  obtain ⟨_, _, _, _, hw⟩ := h
  exact hw.mono fun _ hn => ⟨hn.1, hn.2.1⟩

theorem claim_le (C : ℝ) (hc : 0 < C) (n k : ℕ) (hk : 0 < k) : claimCut C n k ≤ n := by
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
  unfold claimCut
  exact (sub_le_self _ (by positivity)).trans
    ((sub_le_self _ (by positivity)).trans (by linarith [(Nat.cast_nonneg (α := ℝ) n)]))

/-- This is a sufficient probabilistic input, not a claim that the input holds. -/
def RareMedium (C : ℝ) : Prop :=
  ∀ w : ℕ → ℕ, LogWidth w →
    Tendsto (fun n => prob (fun ω : Sample n (w n) =>
      LeanMedium (formula ω) (witnessLimit n (w n)) ⌊claimCut C n (w n)⌋₊)) atTop (𝓝 0)

theorem claim_transfer {C : ℝ} (hc : 0 < C) (hm : RareMedium C)
    (hh : ∀ w : ℕ → ℕ, LogWidth w → Tendsto (fun n => prob (fun ω : Sample n (w n) =>
      HallBad (formula ω) (witnessLimit n (w n)))) atTop (𝓝 0)) :
    HighDegree.{u} (claimCut C) := by
  intro w hw
  have hv := hw.eventually_valid
  have hs := sat_prob_tendsto_zero w (hv.mono fun _ h => h.2)
  have hsum := hs.add ((hh w hw).add (hm w hw))
  simp only [zero_add] at hsum
  let E (n : ℕ) := (Success.{u} (claimCut C n (w n)) : Sample n (w n) → Prop)
  have hz : Tendsto (fun n => prob (fun ω => ¬ E n ω)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => prob_nonneg _) ?_ hsum
    filter_upwards [hv] with n hn
    have hL : 1 ≤ witnessLimit n (w n) := by
      have hn' : 0 < n := hn.1.trans_le hn.2
      exact Nat.ceil_pos.mpr (div_pos (by positivity) (Real.sqrt_pos_of_pos (by exact_mod_cast hn.1)))
    refine le_trans ?_ (add_le_add (le_refl _) (prob_union _ _))
    refine le_trans ?_ (prob_union _ _)
    apply prob_mono
    intro ω h
    by_contra! he
    exact h (success_of_exclusions hL (claim_le C hc _ _ hn.1) he.1 he.2.1 he.2.2)
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub hz
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hv] with n hn
  simp only [prob_compl hn.2, sub_sub_cancel, E]

end ProofComplexity
