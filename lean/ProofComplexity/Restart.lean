module
public import ProofComplexity.Records

/-! Simultaneous switches and the restricted potential at a restart, Round 13 §5. -/

@[expose] public section
namespace ProofComplexity.Records
open Finset
open scoped Classical

variable {n k L t h i H l : ℕ} {ω : Sample n k} {B : Finset (Clause (Fin n))}
  {T : Finset (Fin n)} {idx : ℕ → Index n k} {pos : ℕ → Fin n}
  {a e : Index n k → ℕ} {V : Index n k → Finset (Fin n)}

/-- Use one representative for each witness clause across all cuts, retaining
    the original draw choices in the entire main list, including padding. -/
theorem Description.representatives (r : Description ω B T L t h idx pos a e V)
    (hb : B ⊆ formula ω) :
    ∃ A : Finset (Index n k), pref idx t ⊆ A ∧ A.image (drawClause ∘ ω) = B ∧
      Set.InjOn (drawClause ∘ ω) ↑A := by
  let f := drawClause ∘ ω
  let J := pref idx t
  have hinj : Set.InjOn f ↑J := by
    intro j hj u hu he
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hj
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hu
    exact congrArg idx (r.ordered.distinct hm hq he)
  have pick (c : ↥B) : ∃ j, f j = c.val ∧ (c.val ∈ J.image f → j ∈ J) := by
    by_cases hc : c.val ∈ J.image f
    · obtain ⟨j, hj, he⟩ := mem_image.mp hc
      exact ⟨j, he, fun _ => hj⟩
    · obtain ⟨j, he⟩ := mem_formula.mp (hb c.property)
      exact ⟨j, he, fun h => (hc h).elim⟩
  choose g hg ht using pick
  refine ⟨B.attach.image g, ?_, ?_, ?_⟩
  · intro j hj
    have hB : f j ∈ B := by
      obtain ⟨m, _, rfl⟩ := mem_image.mp hj
      exact r.ordered.rows m
    let c : ↥B := ⟨f j, hB⟩
    exact mem_image.mpr ⟨c, mem_attach _ _, hinj (ht c (mem_image_of_mem f hj)) hj (hg c)⟩
  · change (B.attach.image g).image f = B
    rw [image_image, show f ∘ g = Subtype.val from funext hg]
    exact attach_image_val
  · intro j hj u hu he
    obtain ⟨c, _, rfl⟩ := mem_image.mp hj
    obtain ⟨d, _, rfl⟩ := mem_image.mp hu
    exact congrArg g (Subtype.ext ((hg c).symm.trans (he.trans (hg d))))

/-- Residual widths at the end of the run are no greater than at selection. -/
private theorem final_sum {C P : Finset (Clause (Fin n))} {U W Z : Finset (Fin n)}
    {s q : ℝ} (run : Run B (B \ C) C T U W l P Z s q) (hc : C ⊆ B) (hw : W ⊆ U) :
    (∑ c ∈ P \ C, (7/6:ℝ)^(c.vars ∩ (U \ Z)).card) ≤ q := by
  induction run with
  | start => simp
  | @step m P Z s q c v old row fresh _ _ ih =>
    have hn := (mem_sdiff.mp row).2
    have hnc : c ∉ C := fun h => hn ((old.invariants hc hw).1 h)
    have he : insert c P \ C = insert c (P \ C) := by
      ext x
      simp only [mem_sdiff, mem_insert]
      grind
    rw [he, sum_insert (fun h => hn (mem_sdiff.mp h).1), add_comm]
    have hle (d : Clause (Fin n)) :
        (7/6:ℝ)^(d.vars ∩ (U \ insert v Z)).card ≤ (7/6:ℝ)^(d.vars ∩ (U \ Z)).card :=
      pow_le_pow_right₀ (by norm_num) (card_le_card (inter_subset_inter (Subset.refl _)
        (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _))))
    exact add_le_add ((sum_le_sum fun d _ => hle d).trans ih) (hle c)

/-- Switch the index matching back to a matching of witness clauses. -/
private theorem image_match {I : Finset (Index n k)} {W : Finset (Fin n)}
    (inj : Set.InjOn (drawClause ∘ ω) ↑I)
    (hm : Matches (fun j => (ω j).1.val \ T) I W) :
    Matches (fun c => c.vars \ T) (I.image (drawClause ∘ ω)) W := by
  let J := I.image (drawClause ∘ ω)
  choose g hg he using fun c : ↥J => mem_image.mp c.property
  obtain ⟨hs, f, hf, h⟩ := hm
  refine ⟨(card_image_of_injOn inj).trans hs, fun c => f ⟨g c, hg c⟩, ?_, ?_⟩
  · intro c d eq
    have heq : g c = g d := congrArg Subtype.val (hf eq)
    exact Subtype.ext ((he c).symm.trans ((congrArg _ heq).trans (he d)))
  · intro c
    change f ⟨g c, hg c⟩ ∈ W ∩ (c.val.vars \ T)
    rw [← he c]
    exact h ⟨g c, hg c⟩

private theorem endpoints {C : Finset (Clause (Fin n))} {W : Finset (Fin n)}
    (hc : C ⊆ B) (hm : Matches (fun c => c.vars \ T) C W) : W ⊆ outside B T := by
  obtain ⟨hs, f, hf, h⟩ := hm
  have eq : C.attach.image f = W := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      obtain ⟨c, _, rfl⟩ := mem_image.mp hv
      exact (mem_inter.mp (h c)).1
    · rw [card_image_of_injective _ hf, card_attach, hs]
  intro v hv
  obtain ⟨c, _, rfl⟩ := mem_image.mp (eq.symm ▸ hv : v ∈ C.attach.image f)
  exact mem_biUnion.mpr ⟨c.val, hc c.property, (mem_inter.mp (h c)).2⟩

/-- A successful cut changes at most 4l old and 5l new positions. The
    continuation has l distinct witness indices and may share indices with
    other continuations. Only indices unused at restart enter the potential. -/
theorem Description.restart (r : Description ω B T L t h idx pos a e V)
    (lean : ¬ Removable B T) {A S : Finset (Index n k)} {Y : Finset (Fin n)}
    (ha : pref idx t ⊆ A) (hb : A.image (drawClause ∘ ω) = B)
    (inj : Set.InjOn (drawClause ∘ ω) ↑A)
    (hi : i ≤ t) (hv : i ≤ (outside B T).card)
    (hs : S ⊆ pref idx i \ pref idx (i-H)) (hsize : S.card = 4*l)
    (hy : Disjoint Y (T ∪ pref pos i)) (sw : Matches (fun j => (ω j).1.val \ T) S Y) :
    ∃ U : Finset (Fin n), T ⊆ U ∧ U.card = T.card + i + l ∧
      (U \ (T ∪ pref pos i)).card ≤ 5*l ∧
      ((T ∪ pref pos i) \ U).card ≤ 4*l ∧
      3*l ≤ ((Ioc (i-H) i).image pos \ U).card ∧
      ∃ D ⊆ A \ pref idx i, D.card = l ∧
        (∑ j ∈ D, (7/6:ℝ)^((ω j).1.val \ U).card) ≤
          70 * (∑ j ∈ A \ pref idx i, (7/8:ℝ)^((ω j).1.val \ U).card) + 49/36*l := by
  let f := drawClause ∘ ω
  let C := (pref idx i).image f
  have hia := (pref_mono idx hi).trans ha
  have hc : C ⊆ B := (image_mono f hia).trans hb.le
  have hs' : pref idx (i-H) ⊆ pref idx i \ S := by
    intro j hj
    exact mem_sdiff.mpr ⟨pref_mono idx (Nat.sub_le _ _) hj, fun h => (mem_sdiff.mp (hs h)).2 hj⟩
  obtain ⟨W, hm, hr, _, _, homit⟩ := local_rematch (r.matches hi hv)
    (r.matches ((Nat.sub_le i H).trans hi) ((Nat.sub_le i H).trans hv)) sw
    (hs.trans sdiff_subset) hs' (pref_mono pos (Nat.sub_le _ _)) (hy.mono_right subset_union_right)
  have hwc : W.card = i := hm.1.symm.trans (pref_card r.distinct hi)
  have hvc := pref_card r.ordered.injective hi
  have matchC := image_match (inj.mono (coe_subset.mpr hia)) hm
  have hw := endpoints hc matchC
  have enough : W.card + l ≤ (outside B T).card := by
    have he := card_le_card (sdiff_subset_sdiff (r.ordered.actual i hi hv).1 (Subset.refl W))
    rw [homit, hsize, card_sdiff_of_subset hw] at he
    have := card_le_card hw
    omega
  obtain ⟨P, Z, s, q, run⟩ := extend_run (U := outside B T) lean rfl hc hw matchC (Subset.refl _) enough
  obtain ⟨hp, hpB, hwz, hz, hpc, hzc, _⟩ := run.invariants hc hw
  obtain ⟨hsZ, hlo, hhi⟩ := switch_bounds hr hwz (homit.trans hsize)
    (hwc.trans hvc.symm) (by omega)
  have ht : Disjoint T Z := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨_, _, hm⟩ := mem_biUnion.mp (hz hx')
    exact (mem_sdiff.mp hm).2 hx
  let U := T ∪ Z
  have he : (T ∪ pref pos i) \ U = pref pos i \ Z := by
    have hd := r.ordered.avoid.mono_right (pref_mono pos hi)
    simp only [U, Finset.ext_iff, mem_sdiff, mem_union, disjoint_left] at hd ⊢
    grind
  refine ⟨U, subset_union_left, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show U = T ∪ Z from rfl, card_union_of_disjoint ht, hzc, hwc, Nat.add_assoc]
  · refine le_trans (card_le_card ?_) hhi
    intro x hx
    obtain ⟨h, hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_union.mp h).resolve_left (fun h => hn (mem_union_left _ h)),
      fun h => hn (mem_union_right _ h)⟩
  · rw [he, ← hsize, ← homit]
    exact card_le_card (sdiff_subset_sdiff (Subset.refl _) hwz)
  · refine hlo.trans (card_le_card ?_)
    intro x hx
    obtain ⟨h, hn⟩ := mem_sdiff.mp (hsZ hx)
    refine mem_sdiff.mpr ⟨?_, fun h => (mem_sdiff.mp (he.symm ▸ hx :
      x ∈ (T ∪ pref pos i) \ U)).2 h⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (mem_Ioc.mpr ⟨lt_of_not_ge fun hj' =>
      hn (mem_image_of_mem _ (mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1,hj'⟩)), (mem_Ioc.mp hj).2⟩)
  · let J := A \ pref idx i
    let D := J.filter fun j => f j ∈ P
    have hj : J.image f = B \ C := by rw [show J = A \ pref idx i from rfl,
      image_sdiff_of_injOn inj hia, hb]
    have hd : D.image f = P \ C := by
      have h : D.image f = J.image f ∩ P := by
        ext c
        simp only [D, mem_image, mem_filter, mem_inter]
        grind
      rw [h, hj]
      simp only [Finset.ext_iff, mem_inter, mem_sdiff, subset_iff] at hpB ⊢
      grind
    have hD : D ⊆ J := filter_subset _ _
    have hJ : J ⊆ A := sdiff_subset
    have injJ := inj.mono (coe_subset.mpr hJ)
    have injD := injJ.mono (coe_subset.mpr hD)
    refine ⟨D, hD, ?_, ?_⟩
    · rw [← card_image_of_injOn injD, hd, card_sdiff_of_subset hp, hpc]
      omega
    have aux (c : Clause (Fin n)) (h : c ∈ B) :
        c.vars ∩ (outside B T \ Z) = c.vars \ U := by
      ext x
      simp only [U, mem_sdiff, mem_inter, mem_union]
      have hs : x ∈ outside B T → x ∉ T := by
        intro hx
        obtain ⟨_, _, hv⟩ := mem_biUnion.mp hx
        exact (mem_sdiff.mp hv).2
      have ht : x ∈ c.vars → x ∉ T → x ∈ outside B T :=
        fun h1 h2 => mem_biUnion.mpr ⟨c, h, mem_sdiff.mpr ⟨h1, h2⟩⟩
      tauto
    have cost := (final_sum run hc hw).trans run.budget.2
    unfold potential at cost
    rw [← hd, ← hj, sum_image injD, sum_image injJ] at cost
    have eq (R : Finset (Index n k)) (hR : R ⊆ A) (b : ℝ) :
        (∑ j ∈ R, b^((f j).vars ∩ (outside B T \ Z)).card) =
        ∑ j ∈ R, b^((ω j).1.val \ U).card := by
      refine sum_congr rfl fun j h => ?_
      rw [aux _ (hb ▸ mem_image_of_mem f (hR h))]
      rfl
    rw [eq D (hD.trans hJ), eq J hJ] at cost
    exact cost

end ProofComplexity.Records
