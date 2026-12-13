module
public import ProofComplexity.Law
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace ProofComplexity
open Finset
variable {ι : Type} [DecidableEq ι]

private theorem telescope (a : Finset ι → ℝ) (x : ι → ℝ) (hx : ∀ i, x i < 1)
    (S : Finset ι)
    (step : ∀ T ⊂ S, ∀ i ∉ T, (1-x i)*a T ≤ a (insert i T))
    (T : Finset ι) (ht : T ⊆ S) : (∏ i ∈ S \ T, (1-x i))*a T ≤ a S := by
  suffices ∀ R : Finset ι, R ⊆ S → Disjoint R T →
      (∏ i ∈ R, (1-x i))*a T ≤ a (R ∪ T) by
    simpa only [sdiff_union_of_subset ht] using
      this (S \ T) sdiff_subset (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
  intro R
  induction R using Finset.induction_on with
  | empty => simp
  | insert i R hi ih =>
    intro hr hd
    obtain ⟨his, hr⟩ := insert_subset_iff.mp hr
    obtain ⟨hit, hd⟩ := disjoint_insert_left.mp hd
    have hnot : i ∉ R ∪ T := by simp [hi, hit]
    rw [prod_insert hi, mul_assoc, insert_union]
    exact (mul_le_mul_of_nonneg_left (ih hr hd) (sub_nonneg.mpr (hx i).le)).trans
      (step _ ⟨union_subset hr ht, fun h => hnot (h his)⟩ i hnot)

/-- Asymmetric local lemma in avoidance-count form. a S is the mass avoiding S.
    The loss bound discards the neighbours before testing event i. -/
theorem asymmetric_lll (a : Finset ι → ℝ) (x : ι → ℝ) (N : ι → Finset ι)
    (ha : ∀ S, 0 ≤ a S) (ha0 : 0 < a ∅)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (loss : ∀ S i, i ∉ S → a S - a (insert i S) ≤
      x i * (∏ j ∈ N i, (1 - x j)) * a (S \ N i)) (S : Finset ι) :
    0 < a S := by
  have hstep (T : Finset ι) : ∀ i ∉ T, (1-x i)*a T ≤ a (insert i T) := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro i hi
      have ht := telescope a x (fun j => (hx j).2) T ih (T \ N i) sdiff_subset
      have hs : T \ (T \ N i) ⊆ N i := by
        intro j hj
        simp only [mem_sdiff] at hj
        tauto
      have hp : (∏ j ∈ N i, (1-x j)) ≤ ∏ j ∈ T \ (T \ N i), (1-x j) := by
        exact prod_le_prod_of_subset_of_le_one₀ hs
          (fun j _ => sub_nonneg.mpr (hx j).2.le) (fun j _ _ => sub_le_self _ (hx j).1)
      have h := (mul_le_mul_of_nonneg_right hp (ha _)).trans ht
      have h' := loss T i hi
      rw [mul_assoc] at h'
      have := h'.trans (mul_le_mul_of_nonneg_left h (hx i).1)
      linarith
  exact lt_of_lt_of_le (mul_pos (prod_pos fun i _ => sub_pos.mpr (hx i).2) ha0)
    (telescope a x (fun i => (hx i).2) S (fun T _ => hstep T) ∅ (empty_subset _))

omit [DecidableEq ι] in
/-- The numerical local lemma test for unused clauses of residual width ≥ 3. -/
theorem residual_test (j : ℕ) (N : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ N, 0 ≤ w i ∧ w i ≤ 1/2)
    (light : (∑ i ∈ N, w i) ≤ (j:ℝ)/10) :
    (1/2:ℝ)^j ≤ (3/4:ℝ)^j * ∏ i ∈ N, (1-w i) := by
  have hlog (i : ι) (hi : i ∈ N) : -2*w i ≤ Real.log (1-w i) := by
    obtain ⟨ha,hb⟩ := hw i hi
    have hp : 0 < 1-w i := by linarith
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at h
    have he : (1-w i)⁻¹ ≤ 1 + 2*w i := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith [mul_nonneg ha (show 0 ≤ 1/2 - w i by linarith)]
    linarith
  have h : Real.exp (↑j * (-(1:ℝ)/5)) ≤ ∏ i ∈ N, (1-w i) := by
    apply (Real.le_log_iff_exp_le (prod_pos (fun i hi => by linarith [(hw i hi).2]))).mp
    rw [Real.log_prod (fun i hi => by linarith [(hw i hi).2])]
    have hsum := Finset.sum_le_sum hlog
    rw [← Finset.mul_sum] at hsum
    linarith
  rw [Real.exp_nat_mul] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1:ℝ)/5)]) _

end ProofComplexity
