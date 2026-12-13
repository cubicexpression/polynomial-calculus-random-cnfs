module
public import ProofComplexity.LocalLemma
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace ProofComplexity
open Finset
open scoped Classical
variable {ι σ : Type} [DecidableEq ι] [DecidableEq σ] [Fintype σ]

/-- Indexed bad events on the cube are empty or forbid one pattern on their scope.
    The indices need not be distinct as residual clauses. -/
theorem heavy_variable (V : ι → Finset σ) (bad : ι → Finset σ → Prop)
    (depends : ∀ i s t, s ∩ V i = t ∩ V i → (bad i s ↔ bad i t))
    (unique : ∀ i s t, bad i s → bad i t → s ∩ V i = t ∩ V i)
    (wide : ∀ i, 3 ≤ (V i).card) [Fintype ι]
    (blocked : ∀ t, ∃ i, bad i t) :
    ∃ v : σ, 1/10 < ∑ i : ι with v ∈ V i, (3/4:ℝ)^(V i).card := by
  by_contra! light
  let w (i : ι) := (3/4:ℝ)^(V i).card
  let N (i : ι) := univ.filter fun j => ¬ Disjoint (V i) (V j)
  let good (S : Finset ι) := univ.filter fun t => ∀ j ∈ S, ¬ bad j t
  let a (S : Finset ι) : ℝ := (good S).card
  have hw (i : ι) : 0 ≤ w i ∧ w i ≤ 1/2 := by
    refine ⟨by unfold w; positivity, ?_⟩
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (wide i) :
      (3/4:ℝ)^(V i).card ≤ (3/4)^3).trans (by norm_num)
  have hN (i : ι) : ∑ j ∈ N i, w j ≤ ((V i).card : ℝ)/10 := by
    let L (v : σ) := univ.filter fun j => v ∈ V j
    have hsub : N i ⊆ (V i).biUnion L := by
      intro j hj
      obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
      exact mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨mem_univ _, hv'⟩⟩
    calc
      _ ≤ ∑ j ∈ (V i).biUnion L, w j :=
        sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (hw j).1)
      _ ≤ ∑ v ∈ V i, ∑ j ∈ L v, w j := by
        suffices ∀ A : Finset σ, ∑ j ∈ A.biUnion L, w j ≤ ∑ v ∈ A, ∑ j ∈ L v, w j from this _
        intro A
        induction A using Finset.induction_on with
        | empty => simp
        | insert v A hv ih =>
          rw [biUnion_insert, sum_insert hv]
          have he := sum_union_inter (s₁ := L v) (s₂ := A.biUnion L) (f := w)
          have hpos : 0 ≤ ∑ j ∈ L v ∩ A.biUnion L, w j := sum_nonneg fun j _ => (hw j).1
          linarith
      _ ≤ ∑ _v ∈ V i, (1/10:ℝ) := sum_le_sum fun v _ => light v
      _ = _ := by simp; ring
  have loss (S : Finset ι) (i : ι) (_ : i ∉ S) :
      a S - a (insert i S) ≤ w i * (∏ j ∈ N i, (1-w j)) * a (S \ N i) := by
    let lost := good S \ good (insert i S)
    have info (t : ↥lost) : bad i t.val ∧ ∀ j ∈ S, ¬ bad j t.val := by
      obtain ⟨ht, hn⟩ := mem_sdiff.mp t.property
      have h := (mem_filter.mp ht).2
      refine ⟨?_, h⟩
      by_contra hb
      exact hn (mem_filter.mpr ⟨mem_univ _, by simpa [h, hb]⟩)
    let fill (x : ↥lost × ↥(V i).powerset) := (x.1.val \ V i) ∪ x.2.val
    have ok (x : ↥lost × ↥(V i).powerset) : fill x ∈ good (S \ N i) := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro j hj
      obtain ⟨hj, hn⟩ := mem_sdiff.mp hj
      have hd : Disjoint (V i) (V j) := by simpa [N] using hn
      have he : fill x ∩ V j = x.1.val ∩ V j := by
        have hsub := mem_powerset.mp x.2.property
        ext v
        by_cases h : v ∈ V j
        · have hv := disjoint_right.mp hd h
          have hv' : v ∉ x.2.val := fun hv' => hv (hsub hv')
          simp [fill, h, hv, hv']
        · simp [h]
      exact fun h => (info x.1).2 j hj ((depends _ _ _ he).mp h)
    have inj : Function.Injective fill := by
      intro x y h
      have eq := unique i _ _ (info x.1).1 (info y.1).1
      have hx := mem_powerset.mp x.2.property
      have hy := mem_powerset.mp y.2.property
      apply Prod.ext <;> apply Subtype.ext <;> ext v <;>
        simp only [fill, Finset.ext_iff, subset_iff, mem_union, mem_inter, mem_sdiff] at h eq hx hy ⊢ <;>
        grind
    have hcount := Fintype.card_le_of_injective
      (fun x => (⟨fill x, ok x⟩ : ↥(good (S \ N i))))
      (fun _ _ h => inj (congrArg (fun y : ↥(good (S \ N i)) => y.val) h))
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_powerset, Fintype.card_coe] at hcount
    have hsub : good (insert i S) ⊆ good S := fun t ht => mem_filter.mpr
      ⟨mem_univ _, fun j hj => (mem_filter.mp ht).2 j (mem_insert_of_mem hj)⟩
    have he : a S - a (insert i S) = (lost.card : ℝ) := by
      rw [show lost = _ from rfl, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
    rw [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (residual_test _ _ w (fun j _ => hw j) (hN i)) (show 0 ≤ a _ from Nat.cast_nonneg _))
    rw [div_pow, one_pow, one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    unfold a
    exact_mod_cast hcount
  have hp := asymmetric_lll a w N (fun _ => Nat.cast_nonneg _)
    (by simp [a, good]) (fun i => ⟨(hw i).1, (hw i).2.trans_lt (by norm_num)⟩) loss univ
  have he : good univ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨i, hi⟩ := blocked t
    exact (mem_filter.mp ht).2 i (mem_univ _) hi
  simp [a, he] at hp

end ProofComplexity
