module
public import ProofComplexity.Matching
public import ProofComplexity.Potential

@[expose] public section
namespace ProofComplexity
open Finset
open scoped Classical
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {B C H : Finset (Clause σ)} {T V U : Finset σ}

/-- The matching can be changed at each step. H contains the clauses unused
    at the last restart. The residual width is charged before the addition. -/
def Paid (H : Finset (Clause σ)) (Y : Finset σ) (c : Clause σ) (v : σ) : Prop :=
  let gain := potential H (Y.erase v) - potential H Y
  ((c.vars ∩ Y).card : ℝ) ≤ 420 * gain ∧
    (7/6:ℝ)^(c.vars ∩ Y).card ≤ 70 * gain + 49/36

omit [Fintype σ] in
private theorem paid_short {c : Clause σ} {Y : Finset σ} {v : σ}
    (hc : c ∈ H) (hv : v ∈ Y) (hs : (c.vars ∩ Y).card < 3)
    (direct : (c.vars ∩ Y).Nonempty → v ∈ c.vars) : Paid H Y c v := by
  have hmono := potential_mono H (erase_subset v Y)
  refine ⟨?_, ?_⟩
  · by_cases h : (c.vars ∩ Y).Nonempty
    · have hh := potential_gain hv (singleton_subset_iff.mpr hc)
        (by simpa using direct h)
      rw [sum_singleton] at hh
      have hmin := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num)
        (show (c.vars ∩ Y).card ≤ 2 by omega)
      have hle : ((c.vars ∩ Y).card : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hs
      linarith
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
      linarith
  · have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 7/6)
      (show (c.vars ∩ Y).card ≤ 2 by omega)
    linarith

omit [Fintype σ] in
private theorem paid_heavy {c : Clause σ} {Y : Finset σ} {v : σ}
    (h : (7/6:ℝ)^(c.vars ∩ Y).card ≤ 70 * (potential H (Y.erase v) - potential H Y)) :
    Paid H Y c v := by
  have hpow := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/6 by norm_num) (c.vars ∩ Y).card
  norm_num at hpow
  constructor <;> linarith

omit [Fintype σ] in
private theorem largest_frozen (C : Finset (Clause σ)) (T V : Finset σ) :
    ∃ E ⊆ C, ∃ R ⊆ V, Matches (fun c => c.vars \ T) E R ∧
      E.biUnion (fun c => c.vars \ T) ⊆ R ∧
      ∀ E' ⊆ C, ∀ R' ⊆ V, Matches (fun c => c.vars \ T) E' R' →
        E'.biUnion (fun c => c.vars \ T) ⊆ R' → R'.card ≤ R.card := by
  let var := fun c : Clause σ => c.vars \ T
  let sets := V.powerset.filter fun R => ∃ E ⊆ C, Matches var E R ∧ E.biUnion var ⊆ R
  have hn : sets.Nonempty := ⟨∅, mem_filter.mpr ⟨by simp, ∅, empty_subset _, Matches.empty _, by simp⟩⟩
  obtain ⟨R, hr, hm⟩ := exists_max_image sets Finset.card hn
  obtain ⟨hr, E, he, hmatch, hsub⟩ := mem_filter.mp hr
  exact ⟨E,he,R,mem_powerset.mp hr,hmatch,hsub,
    fun E' he' R' hr' hm' hs' => hm _ (mem_filter.mpr
      ⟨mem_powerset.mpr hr', E', he', hm', hs'⟩)⟩

/-- Extend any prefix bijection. Choosing a largest closed frozen part
    compresses the sequence of unsuccessful searches before this step. -/
theorem order_step (lean : ¬ Removable B T) (hu : U = B.biUnion (fun c => c.vars \ T))
    (hc : C ⊆ B) (hv : V ⊆ U) (hm : Matches (fun c => c.vars \ T) C V)
    (hh : B \ C ⊆ H) (more : (U \ V).Nonempty) :
    ∃ c ∈ B \ C, ∃ v ∈ U \ V, Matches (fun b => b.vars \ T) (insert c C) (insert v V) ∧
      Paid H (U \ V) c v := by
  let var (c : Clause σ) := c.vars \ T
  obtain ⟨E,he,R,hr,hmE,closed,maximal⟩ := largest_frozen C T V
  let Y := U \ V
  let A := U \ R
  have avoid : Disjoint T U := by
    rw [hu]
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨_,_, h⟩ := mem_biUnion.mp hi'
    exact (mem_sdiff.mp h).2 hi
  have hy : Y ⊆ A := sdiff_subset_sdiff (Subset.refl _) hr
  have touch : ∃ c ∈ B, ¬ Disjoint c.vars A := by
    obtain ⟨i,hi⟩ := more
    have hu' := (mem_sdiff.mp hi).1
    rw [hu] at hu'
    obtain ⟨c,hc',h⟩ := mem_biUnion.mp hu'
    exact ⟨c,hc',not_disjoint_iff.mpr ⟨i,(mem_sdiff.mp h).1,hy hi⟩⟩
  have incl : risk B C A ⊆ B \ C := fun _ h =>
    mem_sdiff.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have direct (c : Clause σ) (h : c ∈ B \ C) (v : σ) (hv' : v ∈ Y) (hcv : v ∈ c.vars) :
      Matches var (insert c C) (insert v V) :=
    hm.insert (mem_sdiff.mp h).2 (mem_sdiff.mp hv').2
      (mem_sdiff.mpr ⟨hcv,disjoint_right.mp avoid (mem_sdiff.mp hv').1⟩)
  by_cases hs : ∃ c ∈ risk B C A, (c.vars ∩ Y).card < 3
  · obtain ⟨c,hc',hw⟩ := hs
    refine ⟨c,incl hc',?_⟩
    by_cases hn : (c.vars ∩ Y).Nonempty
    · obtain ⟨v,hv'⟩ := hn
      obtain ⟨hcv,hy'⟩ := mem_inter.mp hv'
      exact ⟨v,hy',direct c (incl hc') v hy' hcv,paid_short (hh (incl hc')) hy' hw (fun _ => hcv)⟩
    have ht : ¬ var c ⊆ R := by
      obtain ⟨i,hi,ha⟩ := not_disjoint_iff.mp (mem_filter.mp hc').2.2
      obtain ⟨hU,hn⟩ := mem_sdiff.mp ha
      exact fun h => hn (h (mem_sdiff.mpr ⟨hi,disjoint_right.mp avoid hU⟩))
    have hU : (insert c C).biUnion var ⊆ U := by
      rw [hu]
      exact biUnion_subset_biUnion_of_subset_left var (insert_subset_iff.mpr
        ⟨(mem_sdiff.mp (incl hc')).1,hc⟩)
    rcases augment_or_freeze hm he hr hmE closed (mem_sdiff.mp (incl hc')).2 ht hv hU with
      ⟨v,hv',hm'⟩ | ⟨E',he',R',hr',_,lt,m',cl',_⟩
    · exact ⟨v,hv',hm',paid_short (hh (incl hc')) hv' hw (fun h => (hn h).elim)⟩
    · exact ((card_lt_card lt).not_ge (maximal E' he' R' hr' m' cl')).elim
  · push Not at hs
    obtain ⟨t,ht⟩ := (hm.active he hr hmE closed).sat
    have fixed : ∀ c ∈ C, ¬ Disjoint c.vars A →
        ∃ i ∈ c.vars, i ∈ A \ Y ∧ ¬ (i ∈ t ↔ i ∈ c.neg) := by
      intro c hcc hit
      have hne : c ∉ E := by
        obtain ⟨i,hi,ha⟩ := not_disjoint_iff.mp hit
        obtain ⟨hiU,hiR⟩ := mem_sdiff.mp ha
        exact fun h => hiR (closed (mem_biUnion.mpr
          ⟨c,h,mem_sdiff.mpr ⟨hi,disjoint_right.mp avoid hiU⟩⟩))
      obtain ⟨i,hi,hn⟩ := ht c (mem_sdiff.mpr ⟨hcc,hne⟩)
      obtain ⟨hvr,hic⟩ := mem_inter.mp hi
      obtain ⟨hiV,hiR⟩ := mem_sdiff.mp hvr
      exact ⟨i,hic,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv hiV,hiR⟩,
        fun h => (mem_sdiff.mp h).2 hiV⟩,hn⟩
    obtain ⟨v,hv',hw⟩ := projected_heavy lean (avoid.mono_right sdiff_subset)
      touch hy ⟨t,fixed⟩ hs
    obtain ⟨c,hc',hp⟩ := heavy_choice hv' ((filter_subset _ _).trans (incl.trans hh))
      (fun _ h => (mem_filter.mp h).2) hw
    obtain ⟨hc',hcv⟩ := mem_filter.mp hc'
    exact ⟨c,incl hc',v,hv',direct c (incl hc') v hv' hcv,paid_heavy hp⟩

end ProofComplexity
