import ProofComplexity.RoundTwo
import ProofComplexity.RoundEight
import ProofComplexity.RoundThirteen

namespace ProofComplexity.WidthAudit
open Filter Topology Real
universe u

def ConnerydWidth (k : ℕ → ℕ) : Prop :=
  Tendsto k atTop atTop ∧ ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, (k n : ℝ) ≤ b * log n

theorem growing {k : ℕ → ℕ} (hw : ConnerydWidth k) : GrowingWidth k := by
  obtain ⟨ht, b, hb, hu⟩ := hw
  refine ⟨ht, ?_⟩
  have hs : Tendsto (fun n : ℕ => sqrt n) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hu, hs.eventually (eventually_ge_atTop (20*b))] with n hk hn
  have hl := log_le_self (sqrt_nonneg (n : ℝ))
  rw [log_sqrt (Nat.cast_nonneg _)] at hl
  have h : 10 * (k n : ℝ) ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left hl hb.le,
      mul_le_mul_of_nonneg_right hn (sqrt_nonneg n), sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast h

def Bound (x : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ → ℕ, ConnerydWidth k →
    Tendsto (fun n => prob (fun ω : Sample n (k n) =>
      ¬ Sat (formula ω : Set (Clause (Fin n))) ∧
      ∀ (K : Type u) [Field K] (d : ℕ), (d : ℤ) ≤ ⌊x n (k n)⌋ →
        ¬ PC (inputs K (formula ω : Set (Clause (Fin n)))) d 1)) atTop (𝓝 1)

theorem two : Bound.{u} (fun n k => (n:ℝ)/2 - (118/100:ℝ)*n/sqrt k) :=
  fun k hk => round_two k (growing hk)

theorem eight : Bound.{u} (fun n k =>
    (n:ℝ)/2 - sqrt (log 2)*n/sqrt k - 1000*log k*n/k) := by
  have he : (fun n k : ℕ => (n:ℝ)/2 - sqrt (log 2)*n/sqrt k - 1000*log k*n/k) = eightCut := by
    funext n k
    unfold eightCut claimCut
    ring
  rw [he]
  exact fun k hk => round_eight k (growing hk)

theorem thirteen : ∃ C : ℝ, 0 < C ∧ Bound.{u} (fun n k =>
    (n:ℝ)/2 - sqrt (log 2)*n/sqrt k - (log k + C)*n/k) := by
  obtain ⟨C, hc, h⟩ := round_thirteen.{u}
  exact ⟨C, hc, fun k hk => h k (growing hk)⟩

#print axioms two
#print axioms eight
#print axioms thirteen
end ProofComplexity.WidthAudit
