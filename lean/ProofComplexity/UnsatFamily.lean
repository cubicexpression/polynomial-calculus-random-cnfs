module
public import ProofComplexity.GuardWidth
public import ProofComplexity.Assembly
public import ProofComplexity.Supply

/-! Existence at the exact sample size. No typicality claim for this construction. -/
@[expose] public section
namespace ProofComplexity
open Finset Filter
open scoped Classical
universe u

theorem hard_supply {N k r : ℕ} (hk : 8 ≤ k) (hn : (4*k)^2 ≤ N) (hn' : N ≤ 2^(8*k))
    (he : 1/2 ≤ prob (Success.{u} (twinCut N k) : Sample N k → Prop))
    (hr : (r:ℝ) ≤ twinCut N k) :
    ∃ ω : Sample N k, ¬ Sat (formula ω : Set (Clause (Fin N))) ∧
      (∀ (K : Type u) [Field K], ¬ PC (inputs K (formula ω : Set (Clause (Fin N)))) r 1) ∧
      Function.Injective (fun i => (ω i).1.val) ∧
      ∀ x : Fin N, (univ.filter fun i => x ∈ (ω i).1.val).card ≤ 128*k*2^k := by
  have hp : 0 < (Fintype.card (Sample N k):ℝ) := by
    rw [card_sample]
    have := Nat.choose_pos (show k ≤ N by nlinarith)
    positivity
  rw [prob, le_div_iff₀ hp] at he
  obtain ⟨ω,hω,hi,ho⟩ := draw_supply hk hn hn' (q := N*2^k)
    (Nat.mul_le_mul_right _ (by omega)) (Success.{u} (twinCut N k))
    (by rw [div_eq_inv_mul]; simpa only [one_div] using he)
  exact ⟨ω,hω.1,fun K _ => hω.2 K r (Int.le_floor.mpr (by simpa using hr)),hi,ho⟩

/-- A deterministic counterexample on a permitted width sequence, with
    distinct supports, bounded occurrences and no satisfying assignment. -/
theorem unsat_family {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n in atTop, let k := guardWidth n
                  let D := ⌊targetCut C n k⌋₊
                  let r := descentSlack C n k
                  ∃ ω : Sample n k, Function.Injective (fun i => (ω i).1.val) ∧
                    (∀ i, ((formula ω).filter fun c => i ∈ c.vars).card ≤ 256*k*2^k) ∧
                    ¬ Sat (formula ω : Set (Clause (Fin n))) ∧ LocalDescentEvent.{u} C ω ∧
                    ∀ (K : Type u) [Field K],
                      ¬ W K ↑(formula ω) (D+r) ⊓ sqSpan (ml (Fin n) K) D ≤ W K ↑(formula ω) (D+r-1) := by
  filter_upwards [guard_parameters hc, guard_base_likely.{u} 0 (by decide)] with n par he
  intro k D r
  obtain ⟨hk,hs,hn,hq,hl,hr,hm,hsmall⟩ := par
  have pl : n/8 ≤ n/3 := by omega
  obtain ⟨base,hu,hard,ub,ob⟩ := hard_supply hk (hs.trans pl) ((Nat.div_le_self _ _).trans hn) he hm
  have hp : (n-n/3)*2^k ≤ 16*(n/8)*2^k := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨pads,_,up,op⟩ := draw_supply hk hs ((Nat.div_le_self _ _).trans hn) hp
    (fun _ => True) (by simp; positivity)
  obtain ⟨ω,hi,ho,hno,hcap,hfail⟩ := assemble_adversary (D := D) base pads
    (by omega) (Nat.div_le_self _ _) hl hr hu hard ub ob up op hsmall
  exact ⟨ω,hi,ho,hno,⟨hcap,fun K _ S h _ => (hfail K).1 S h⟩,fun K _ => (hfail K).2⟩

end ProofComplexity
