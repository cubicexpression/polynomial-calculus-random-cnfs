module
public import ProofComplexity.Remaining
public import ProofComplexity.Transition

/-! Distant main draws at the successful cuts, Round 13 §5. -/

@[expose] public section
namespace ProofComplexity.Records.Entry
open Finset Real
open scoped Classical

variable {n k : ℕ}

def farAt (u : Entry n k) (t h H G l b : ℕ) (ω : Sample n k) : Prop :=
  ∃ Y : Finset (Fin n), Y.card ≤ 5*l ∧ ∃ S : Finset (Index n k),
    S.card ≤ l ∧ l ≤ 5*S.card ∧ ∀ j ∈ S, j ∈ rowsAt u.T.card u.V t ∧
      2*u.e j ≤ k ∧ b*H + G ≤ u.endpoint j ∧
      let D := 2^band G (u.endpoint j - b*H)*G
      (((ω j).1.val \ (u.T ∪ varsAt u.T u.V (b*H) ∪ Y)).card:ℝ) ≤ 200*log ((D:ℝ)/h)

noncomputable def farBad (u : Entry n k) (t h H P l G : ℕ) (W x : ℝ) :=
  (rowSamples u.V u.pool u.e).filter fun ω =>
    ∃ J ⊆ cuts t H P, W ≤ (J.card:ℝ)*l*x^4 ∧ ∀ b ∈ J, u.farAt t h H G l b ω

end ProofComplexity.Records.Entry
