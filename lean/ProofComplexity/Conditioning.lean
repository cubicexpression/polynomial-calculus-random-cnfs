module

public import ProofComplexity.Law

/-! Exact conditioning by the number and permitted region of outside variables. -/

@[expose] public section
namespace ProofComplexity
open Finset
open scoped Classical

theorem choose_frac_le {m n : ℕ} (j : ℕ) (hm : m ≤ n) :
    (m.choose j : ℝ) ≤ (n.choose j : ℝ) * ((m : ℝ) / n)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : j < m
    · have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have h : ((m-j : ℕ) : ℝ) ≤ (↑(n-j : ℕ) : ℝ) * ((m : ℝ) / n) := by
        rw [← mul_div_assoc, le_div_iff₀ hn, Nat.cast_sub hj.le, Nat.cast_sub (hj.le.trans hm)]
        have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
        nlinarith [mul_le_mul_of_nonneg_left hmn (Nat.cast_nonneg (α := ℝ) j)]
      apply le_of_mul_le_mul_right _ (show (0 : ℝ) < ↑(j+1 : ℕ) by positivity)
      rw [← Nat.cast_mul, Nat.choose_succ_right_eq, Nat.cast_mul]
      refine (mul_le_mul ih h (by positivity) (by positivity)).trans_eq ?_
      have e : (n.choose j : ℝ) * ↑(n-j : ℕ) = (n.choose (j+1) : ℝ) * ↑(j+1 : ℕ) := by
        exact_mod_cast (Nat.choose_succ_right_eq n j).symm
      rw [pow_succ, mul_right_comm (n.choose (j+1) : ℝ), ← e]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      positivity

variable {n k e : ℕ}

abbrev RowEvent (V P : Finset (Fin n)) (e : ℕ) (x : Draw n k) : Prop :=
  (x.1.val \ V).card = e ∧ x.1.val \ V ⊆ P

private theorem split_sum (V P : Finset (Fin n)) (he : e ≤ k) (f : Finset (Fin n) → ℝ) :
    (∑ s : Support n k with (s.val \ V).card = e ∧ s.val \ V ⊆ P, f (s.val ∩ V)) =
      ((P \ V).card.choose e : ℝ) * ∑ A ∈ V.powersetCard (k-e), f A := by
  have hu (A B : Finset (Fin n)) (ha : A ∈ V.powersetCard (k-e))
      (hb : B ∈ (P \ V).powersetCard e) :
      (A ∪ B).card = k ∧ (A ∪ B) ∩ V = A ∧ (A ∪ B) \ V = B := by
    obtain ⟨hA, ha⟩ := mem_powersetCard.mp ha
    obtain ⟨hB, hb⟩ := mem_powersetCard.mp hb
    have hd : Disjoint A B := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hB hj)).2 (hA hi)
    rw [card_union_of_disjoint hd, ha, hb]
    refine ⟨by omega, ?_, ?_⟩ <;> ext i <;>
      simp only [mem_union, mem_inter, mem_sdiff, Finset.subset_iff] at hA hB ⊢ <;> grind
  let T := V.powersetCard (k-e) ×ˢ (P \ V).powersetCard e
  have ht (x) (hx : x ∈ T) := hu x.1 x.2 (mem_product.mp hx).1 (mem_product.mp hx).2
  trans ∑ x ∈ T, f x.1
  · refine sum_bij' (fun s _ => (s.val ∩ V, s.val \ V))
      (fun x hx => ⟨x.1 ∪ x.2, (ht x hx).1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro s hs
      obtain ⟨hs, hp⟩ := (mem_filter.mp hs).2
      have hcard := card_sdiff_add_card_inter s.val V
      have hc : s.val.card = k := s.property
      have hi : (s.val ∩ V).card = k-e := by omega
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hi⟩,
        mem_powersetCard.mpr ⟨fun i hi => mem_sdiff.mpr ⟨hp hi, (mem_sdiff.mp hi).2⟩, hs⟩⟩
    · intro x hx
      obtain ⟨hx', hcard⟩ := mem_powersetCard.mp (mem_product.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _, by
        change ((x.1 ∪ x.2) \ V).card = e ∧ (x.1 ∪ x.2) \ V ⊆ P
        rw [(ht x hx).2.2]
        exact ⟨hcard, hx'.trans sdiff_subset⟩⟩
    · intro s _
      exact Subtype.ext ((union_comm _ _).trans (sdiff_union_inter s.val V))
    · intro x hx
      exact Prod.ext (ht x hx).2.1 (ht x hx).2.2
  · simp [T, sum_product, mul_sum]

/-- Every candidate inside set has the same number of completions, including signs.
    The available outside pool excludes any overlap with the inside set of variables. -/
theorem row_sum (V P : Finset (Fin n)) (he : e ≤ k) (f : Finset (Fin n) → ℝ) :
    (∑ x : Draw n k with RowEvent V P e x, f (x.1.val ∩ V)) =
      ((P \ V).card.choose e * (2 : ℝ)^k) * ∑ A ∈ V.powersetCard (k-e), f A := by
  rw [sum_filter, Fintype.sum_sigma]
  simp only [RowEvent, sum_const, card_univ, card_signs, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_sum]
  rw [← sum_filter, split_sum V P he]
  ring

/-- Joint unnormalised conditional expectation. Each draw index occurs exactly once.
    A row with V = univ and e = 0 imposes no restriction. -/
theorem conditional_product (V P : Fin (n * 2^k) → Finset (Fin n))
    (e : Fin (n * 2^k) → ℕ) (he : ∀ i, e i ≤ k)
    (f : Fin (n * 2^k) → Finset (Fin n) → ℝ) :
    (∑ ω : Sample n k with ∀ i, RowEvent (V i) (P i) (e i) (ω i),
      ∏ i, f i ((ω i).1.val ∩ V i)) =
    ∏ i, (((P i \ V i).card.choose (e i) * (2 : ℝ)^k) *
      ∑ A ∈ (V i).powersetCard (k-e i), f i A) := by
  trans ∏ i, ∑ x : Draw n k with RowEvent (V i) (P i) (e i) x, f i (x.1.val ∩ V i)
  · simp only [sum_filter, Fintype.prod_sum, Fintype.prod_ite_zero]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : ∀ i, RowEvent (V i) (P i) (e i) (ω i) <;> simp [h]
  · exact prod_congr rfl fun i _ => row_sum (V i) (P i) (he i) (f i)

end ProofComplexity
