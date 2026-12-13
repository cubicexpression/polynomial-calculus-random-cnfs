module
public import ProofComplexity.Projection

@[expose] public section
namespace ProofComplexity
open Finset
open scoped Classical
variable {σ : Type} [DecidableEq σ] {Y : Finset σ} {H I : Finset (Clause σ)}

noncomputable def potential (H : Finset (Clause σ)) (Y : Finset σ) : ℝ :=
  ∑ c ∈ H, (7/8:ℝ)^(c.vars ∩ Y).card

theorem potential_bounds (H : Finset (Clause σ)) (Y : Finset σ) :
    0 ≤ potential H Y ∧ potential H Y ≤ H.card := by
  unfold potential
  refine ⟨by positivity, ?_⟩
  simpa using (sum_le_sum (s := H) (fun c _ =>
    pow_le_one₀ (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num) (n := (c.vars ∩ Y).card)))

theorem potential_mono (H : Finset (Clause σ)) {Z : Finset σ} (hz : Z ⊆ Y) :
    potential H Y ≤ potential H Z :=
  sum_le_sum fun c _ => pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (card_le_card (inter_subset_inter (Finset.Subset.refl c.vars) hz))

theorem potential_gain {v : σ} (hv : v ∈ Y) (hi : I ⊆ H)
    (touch : ∀ c ∈ I, v ∈ c.vars) :
    (∑ c ∈ I, (7/8:ℝ)^(c.vars ∩ Y).card) ≤
      7 * (potential H (Y.erase v) - potential H Y) := by
  unfold potential
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine le_trans (b := ∑ c ∈ I, 7 * ((7/8:ℝ)^(c.vars ∩ Y.erase v).card -
    (7/8:ℝ)^(c.vars ∩ Y).card)) ?_ ?_
  · apply sum_le_sum
    intro c hc
    have he : c.vars ∩ Y.erase v = (c.vars ∩ Y).erase v := by ext; simp; tauto
    rw [he, ← card_erase_add_one (mem_inter.mpr ⟨touch c hc,hv⟩), pow_succ]
    linarith
  · apply sum_le_sum_of_subset_of_nonneg hi
    intro c _ _
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_pow_of_le_one (by norm_num)
      (by norm_num) (card_le_card (inter_subset_inter (Subset.refl _) (erase_subset _ _)))))

/-- All unused incidences are paid from H, the set unused at restart. -/
theorem heavy_choice {v : σ} (hv : v ∈ Y) (hi : I ⊆ H)
    (touch : ∀ c ∈ I, v ∈ c.vars)
    (heavy : 1/10 < ∑ c ∈ I, (3/4:ℝ)^(c.vars ∩ Y).card) :
    ∃ c ∈ I, (7/6:ℝ)^(c.vars ∩ Y).card ≤
        70 * (potential H (Y.erase v) - potential H Y) := by
  have hne : I.Nonempty := by
    by_contra! h
    simp [h] at heavy
    norm_num at heavy
  obtain ⟨c,hc,hmin⟩ := exists_min_image I (fun c => (c.vars ∩ Y).card) hne
  refine ⟨c,hc,?_⟩
  have ht : (7/6:ℝ)^(c.vars ∩ Y).card * (∑ b ∈ I, (3/4:ℝ)^(b.vars ∩ Y).card)
      ≤ ∑ b ∈ I, (7/8:ℝ)^(b.vars ∩ Y).card := by
    rw [mul_sum]
    apply sum_le_sum
    intro b hb
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by norm_num : (1:ℝ) ≤ 7/6) (hmin b hb)) (by positivity)).trans_eq ?_
    rw [← mul_pow]
    norm_num
  have hl := mul_le_mul_of_nonneg_left heavy.le
    (show (0:ℝ) ≤ (7/6:ℝ)^(c.vars ∩ Y).card by positivity)
  linarith [hl.trans (ht.trans (potential_gain hv hi touch))]

end ProofComplexity
