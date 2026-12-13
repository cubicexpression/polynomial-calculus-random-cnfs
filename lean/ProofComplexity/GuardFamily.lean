module
public import ProofComplexity.UnsatFamily
public import ProofComplexity.GuardCycle
public import ProofComplexity.CycleWidth

/-! Existence of the historical satisfiable example at its ambient width. -/
@[expose] public section
namespace ProofComplexity
open Finset Filter Real
open scoped Classical
universe u

private theorem local_of_occurrences {n k m : ℕ} {C : ℝ} {ω : Sample n k}
    (ho : ∀ i, (univ.filter fun j => i ∈ (ω j).1.val).card ≤ m)
    (small : 2*k*m < descentSlack C n k) : LocalDescentEvent.{u} C ω := by
  constructor
  · intro S _ U hu
    let rows (i) := univ.filter fun j => i ∈ (ω j).1.val
    have h := card_biUnion_le_card_mul U rows m (fun i _ => ho i)
    refine lt_of_le_of_lt (card_le_card ?_) ((h.trans (Nat.mul_le_mul_right m hu)).trans_lt small)
    intro j hj
    obtain ⟨hf,_,hn⟩ := mem_filter.mp hj
    obtain ⟨i,hi,hu⟩ := not_disjoint_iff.mp hn
    exact mem_biUnion.mpr ⟨i,hu,mem_filter.mpr ⟨hf,hi⟩⟩
  · intro K _ S hs _
    refine local_descent K (fun _ h => (formula_width h).le)
      (incidence_of_occurrence ?_ small) hs
    intro i
    rw [formula,filter_image]
    exact card_image_le.trans (ho i)

theorem guarded_family {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n in atTop, let k := guardWidth n
                  let D := ⌊targetCut C n k⌋₊
                  let r := descentSlack C n k
                  ∃ ω : Sample n k, Sat (formula ω : Set (Clause (Fin n))) ∧
                    LocalDescentEvent.{u} C ω ∧
                    ∀ (K : Type u) [Field K],
                      ¬ W K ↑(formula ω) (D+r) ⊓ sqSpan (ml (Fin n) K) D ≤ W K ↑(formula ω) (D+r-1) := by
  filter_upwards [cycle_parameters hc, guard_parameters hc, guard_base_likely.{u} 1 le_rfl,
    eventually_ge_atTop 16] with n cycle par he hn
  intro k D r
  let g := ⌈sqrt n⌉₊
  obtain ⟨hk,hup,hg,hsq,hle,h4,hm,hsmall⟩ := cycle
  obtain ⟨_,hs,_,_,hl,hr,_,_⟩ := par
  have hN : (4*(k-1))^2 ≤ n/3 := (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left 4 (Nat.sub_le k 1)) 2).trans (hs.trans (by omega))
  obtain ⟨base,hu,hard,_,ob⟩ := hard_supply (by omega : 8 ≤ k-1) hN
    ((Nat.div_le_self _ _).trans hup) he hm
  have size : n/3+g ≤ D+r := (Nat.add_le_add_left hle _).trans hl
  have room : n/3+g+(D+r) ≤ n := (Nat.add_le_add_right (Nat.add_le_add_left hle _) _).trans hr
  have h := cyclic_guard base (by omega) hg h4 hsq size room hu hard ob
  change 9 ≤ k at hk
  change Sample (n/3) (k-1) at base
  rw [show guardWidth n-1+1 = k from Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  obtain ⟨ω,hf,ho,hbad⟩ := h
  exact ⟨ω,hf,local_of_occurrences ho hsmall,hbad⟩

end ProofComplexity
