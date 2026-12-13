module

public import ProofComplexity.Run
public import ProofComplexity.Sampling
public import ProofComplexity.Moment
public import Mathlib.Order.Interval.Finset.Nat

/-! One-based records, padding, and batch allowances in the verification of Round 13 §4. -/

@[expose] public section
namespace ProofComplexity.Records
open Finset
open scoped Classical

variable {α : Type} [DecidableEq α] {n k L d t m h : ℕ}
  {B : Finset (Clause (Fin n))} {T : Finset (Fin n)}
  {row : ℕ → Clause (Fin n)} {pos : ℕ → Fin n}

def pref (f : ℕ → α) (a : ℕ) := (Ioc 0 a).image f

theorem pref_mono (f : ℕ → α) : Monotone (pref f) :=
  fun _ _ h => image_mono f (Ioc_subset_Ioc_right h)

theorem pref_card {f : ℕ → α} (inj : Set.InjOn f ↑(Ioc 0 t)) (hm : m ≤ t) :
    (pref f m).card = m := by
  rw [pref, card_image_of_injOn (inj.mono (coe_subset.mpr (Ioc_subset_Ioc_right hm))),
    Nat.card_Ioc, Nat.sub_zero]

private theorem pref_step (f : ℕ → α) (m : ℕ) :
    pref f (m+1) = insert (f (m+1)) (pref f m) := by
  rw [pref, pref, ← insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le m), image_insert]

private theorem pref_update (f : ℕ → α) (x : α) (hm : m ≤ t) :
    pref (Function.update f (t+1) x) m = pref f m := by
  apply image_congr
  intro i hi
  have := (mem_Ioc.mp hi).2
  exact Function.update_of_ne (by omega) _ _

private theorem inj_update {f : ℕ → α} {x : α} (inj : Set.InjOn f ↑(Ioc 0 t))
    (hx : x ∉ pref f t) : Set.InjOn (Function.update f (t+1) x) ↑(Ioc 0 (t+1)) := by
  apply card_image_iff.mp
  rw [← pref, pref_step, Function.update_self, pref_update _ _ le_rfl,
    card_insert_of_notMem hx, pref_card inj le_rfl, Nat.card_Ioc, Nat.sub_zero]

noncomputable def outside (B : Finset (Clause (Fin n))) (T : Finset (Fin n)) :=
  B.biUnion fun c => c.vars \ T

/-- Only actual prefixes must be matched. A padded row has residual width zero. -/
structure Ordered (B : Finset (Clause (Fin n))) (T : Finset (Fin n)) (t : ℕ)
    (row : ℕ → Clause (Fin n)) (pos : ℕ → Fin n) : Prop where
  rows : ∀ i, row i ∈ B
  distinct : Set.InjOn row ↑(Ioc 0 t)
  injective : Set.InjOn pos ↑(Ioc 0 t)
  avoid : Disjoint T (pref pos t)
  actual : ∀ a ≤ t, a ≤ (outside B T).card → pref pos a ⊆ outside B T ∧
    Matches (fun c => c.vars \ T) (pref row a) (pref pos a)
  paid : ∀ i ∈ Ioc 0 t, Paid B (outside B T \ pref pos (i-1)) (row i) (pos i)

theorem Ordered.exhausted (o : Ordered B T t row pos) (hm : m ≤ t)
    (he : (outside B T).card ≤ m) : outside B T ⊆ pref pos m := by
  have h := (o.actual _ (he.trans hm) le_rfl).1
  have eq := eq_of_subset_of_card_le h (pref_card o.injective (he.trans hm)).ge
  exact eq.ge.trans (pref_mono _ he)

private theorem next_record (o : Ordered B T t row pos) (lean : ¬ Removable B T)
    (ht : t < B.card) (room : T.card + t < n) :
    ∃ c ∈ B \ pref row t, ∃ v ∉ T ∪ pref pos t,
      Paid B (outside B T \ pref pos t) c v ∧
      (t < (outside B T).card → insert v (pref pos t) ⊆ outside B T ∧
        Matches (fun c => c.vars \ T) (insert c (pref row t)) (insert v (pref pos t))) := by
  by_cases he : t < (outside B T).card
  · obtain ⟨hz, hm⟩ := o.actual _ le_rfl he.le
    have hc : pref row t ⊆ B := by
      intro c h
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact o.rows i
    have more : (outside B T \ pref pos t).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hz, pref_card o.injective le_rfl]
      omega
    obtain ⟨c, hrow, v, hv, hm', hp⟩ := order_step lean rfl hc hz hm sdiff_subset more
    obtain ⟨hu, hn⟩ := mem_sdiff.mp hv
    obtain ⟨_, _, hi⟩ := mem_biUnion.mp hu
    exact ⟨c, hrow, v, fun h => hn ((mem_union.mp h).resolve_left (mem_sdiff.mp hi).2),
      hp, fun _ => ⟨insert_subset_iff.mpr ⟨hu, hz⟩, hm'⟩⟩
  · obtain ⟨c, hc, hn⟩ := exists_mem_notMem_of_card_lt_card
      ((pref_card o.distinct le_rfl).trans_lt ht)
    have hv : (T ∪ pref pos t).card < (univ : Finset (Fin n)).card := by
      rw [card_union_of_disjoint o.avoid, pref_card o.injective le_rfl, card_univ, Fintype.card_fin]
      exact room
    obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card hv
    refine ⟨c, mem_sdiff.mpr ⟨hc, hn⟩, v, hv, ?_, fun h => (he h).elim⟩
    rw [sdiff_eq_empty_iff_subset.mpr (o.exhausted le_rfl (le_of_not_gt he))]
    norm_num [Paid]

theorem ordered_exists (hn : 0 < n) (lean : ¬ Removable B T)
    (ht : t < B.card) (room : T.card + t ≤ n) :
    ∃ row pos, Ordered B T t row pos := by
  induction t with
  | zero =>
    obtain ⟨c, hc⟩ := card_pos.mp ht
    refine ⟨fun _ => c, fun _ => ⟨0, hn⟩, fun _ => hc, by simp, by simp, by simp [pref], ?_, by simp⟩
    intro a ha _
    have : a = 0 := by omega
    simpa [this, pref] using Matches.empty (fun b : Clause (Fin n) => b.vars \ T)
  | succ t ih =>
    obtain ⟨row, pos, o⟩ := ih (by omega) (by omega)
    obtain ⟨c, hc, v, hv, paid, hm⟩ := next_record o lean (by omega) (by omega)
    obtain ⟨hc, hnc⟩ := mem_sdiff.mp hc
    have hnv : v ∉ pref pos t := fun h => hv (mem_union_right _ h)
    refine ⟨Function.update row (t+1) c, Function.update pos (t+1) v, ?_,
      inj_update o.distinct hnc, inj_update o.injective hnv, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = t+1
      · simpa [h]
      · rw [Function.update_of_ne h]; exact o.rows i
    · rw [pref_step, Function.update_self, pref_update _ _ le_rfl]
      exact disjoint_insert_right.mpr ⟨fun h => hv (mem_union_left _ h), o.avoid⟩
    · intro a ha he
      rcases ha.eq_or_lt with rfl | h
      · rw [pref_step, pref_step, Function.update_self, Function.update_self,
          pref_update _ _ le_rfl, pref_update _ _ le_rfl]
        exact hm he
      · rw [pref_update _ _ (Nat.le_of_lt_succ h), pref_update _ _ (Nat.le_of_lt_succ h)]
        exact o.actual a (Nat.le_of_lt_succ h) he
    · intro i hi
      obtain ⟨hp, hle⟩ := mem_Ioc.mp hi
      rw [pref_update _ _ (show i-1 ≤ t by omega)]
      rcases hle.eq_or_lt with rfl | h
      · simpa using paid
      · rw [Function.update_of_ne h.ne, Function.update_of_ne h.ne]
        exact o.paid i (mem_Ioc.mpr ⟨hp, Nat.le_of_lt_succ h⟩)

def batchEnd (t h i : ℕ) := min t (h * ((i-1)/h + 1))

theorem batch_bounds {i : ℕ} (hh : 0 < h) (hi : i ∈ Ioc 0 t) :
    i ≤ batchEnd t h i ∧ batchEnd t h i ≤ t ∧ batchEnd t h i < i+h := by
  have := Nat.div_add_mod (i-1) h
  have := Nat.mod_lt (i-1) hh
  obtain ⟨_, _⟩ := mem_Ioc.mp hi
  rw [batchEnd, Nat.mul_add, Nat.mul_one]
  omega

theorem Ordered.allowance_card (o : Ordered B T t row pos) (hm : m ≤ t) :
    (T ∪ pref pos m).card = T.card + m := by
  rw [card_union_of_disjoint (o.avoid.mono_right (pref_mono _ hm)), pref_card o.injective hm]

theorem Ordered.residual (o : Ordered B T t row pos) {i a : ℕ} (ha : i-1 ≤ a) :
    (row i).vars \ (T ∪ pref pos a) ⊆ (row i).vars ∩ (outside B T \ pref pos (i-1)) := by
  intro x hx
  obtain ⟨hv, hn⟩ := mem_sdiff.mp hx
  exact mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_biUnion.mpr
    ⟨row i, o.rows i, mem_sdiff.mpr ⟨hv, fun h => hn (mem_union_left _ h)⟩⟩,
    fun h => hn (mem_union_right _ (pref_mono pos ha h))⟩⟩

theorem Ordered.padding (o : Ordered B T t row pos) {i : ℕ}
    (hi : i ∈ Ioc 0 t) (hp : (outside B T).card < i) :
    (row i).vars ⊆ T ∪ pref pos (i-1) := by
  have he := o.exhausted (m := i-1) ((Nat.sub_le _ _).trans (mem_Ioc.mp hi).2) (by omega)
  have hr := o.residual (i := i) le_rfl
  rw [sdiff_eq_empty_iff_subset.mpr he, inter_empty] at hr
  exact sdiff_eq_empty_iff_subset.mp (subset_empty.mp hr)

/-- Telescoping includes padding. On a padded step the exponential cost is one. -/
private theorem Ordered.sums (o : Ordered B T t row pos) (e : ℕ → ℕ)
    (he : ∀ i ∈ Ioc 0 t, e i ≤ ((row i).vars ∩ (outside B T \ pref pos (i-1))).card)
    (hm : m ≤ t) :
    (∑ i ∈ Ioc 0 m, (e i : ℝ)) ≤ 420 * potential B (outside B T \ pref pos m) ∧
    (∑ i ∈ Ioc 0 m, (7/6:ℝ)^(e i)) ≤ 70 * potential B (outside B T \ pref pos m) + 49/36*m := by
  induction m with
  | zero =>
    have := (potential_bounds B (outside B T \ pref pos 0)).1
    rw [Ioc_eq_empty_of_le le_rfl, sum_empty, sum_empty, Nat.cast_zero]
    constructor <;> linarith
  | succ m ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    have hi : m+1 ∈ Ioc 0 t := mem_Ioc.mpr ⟨Nat.succ_pos _, hm⟩
    have hw := (Nat.cast_le (α := ℝ)).mpr (he _ hi)
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 7/6) (he _ hi)
    obtain ⟨hx, hy⟩ := o.paid _ hi
    simp only [Nat.add_sub_cancel] at hw hp hx hy
    have hstep : outside B T \ pref pos (m+1) =
        (outside B T \ pref pos m).erase (pos (m+1)) := by
      rw [pref_step]
      ext; simp; tauto
    rw [← insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le m), sum_insert (by simp),
      sum_insert (by simp), Nat.cast_succ, hstep]
    constructor <;> linarith

abbrev Index (n k : ℕ) := Fin (n * 2^k)

/-- The functions on draw indices pass directly to the product-counting law.
    Unselected positions have no constraints. -/
structure Description (ω : Sample n k) (B : Finset (Clause (Fin n))) (T : Finset (Fin n))
    (L t h : ℕ) (idx : ℕ → Index n k) (pos : ℕ → Fin n) (a e : Index n k → ℕ)
    (V : Index n k → Finset (Fin n)) : Prop where
  ordered : Ordered B T t (fun i => drawClause (ω (idx i))) pos
  distinct : Set.InjOn idx ↑(Ioc 0 t)
  endpoint : ∀ i ∈ Ioc 0 t, a (idx i) = batchEnd t h i
  pool : ∀ j ∈ pref idx t, V j = T ∪ pref pos (a j)
  unused : ∀ j ∉ pref idx t, V j = univ
  count : ∀ j, e j = ((ω j).1.val \ V j).card
  linear : (∑ j ∈ pref idx t, e j) ≤ 840*L
  exponential : (∑ j ∈ pref idx t, (7/6:ℝ)^(e j)) ≤ 200*L

variable {ω : Sample n k} {idx : ℕ → Index n k} {a e : Index n k → ℕ}
  {V : Index n k → Finset (Fin n)}

theorem Description.count_le (r : Description ω B T L t h idx pos a e V) (j : Index n k) :
    e j ≤ k := by
  rw [r.count]
  exact (card_le_card sdiff_subset).trans_eq (ω j).1.property

/-- Transport each actual prefix matching to the chosen sample indices. -/
theorem Description.matches (r : Description ω B T L t h idx pos a e V)
    (hm : m ≤ t) (hv : m ≤ (outside B T).card) :
    Matches (fun j => (ω j).1.val \ T) (pref idx m) (pref pos m) := by
  let c (j : Index n k) := drawClause (ω j)
  let rows := pref (fun i => c (idx i)) m
  have hrow (j) (hj : j ∈ pref idx m) : c j ∈ rows := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_image_of_mem _ hi
  let g (j : ↥(pref idx m)) : ↥rows := ⟨c j, hrow _ j.property⟩
  have inj : Function.Injective g := by
    rintro ⟨j, hj⟩ ⟨l, hl⟩ he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hl
    have eq : c (idx i) = c (idx u) := congrArg Subtype.val he
    exact Subtype.ext (congrArg idx (r.ordered.distinct
      (Ioc_subset_Ioc_right hm hi) (Ioc_subset_Ioc_right hm hu) eq))
  obtain ⟨_, f, hf, h⟩ := (r.ordered.actual m hm hv).2
  exact ⟨(pref_card r.distinct hm).trans (pref_card r.ordered.injective hm).symm,
    f ∘ g, hf.comp inj, fun j => h (g j)⟩

theorem Description.sample (r : Description ω B T L t h idx pos a e V)
    (P : Index n k → Finset (Fin n)) (hp : ∀ j ∈ pref idx t, (ω j).1.val \ V j ⊆ P j) :
    ω ∈ rowSamples V P e := by
  refine mem_filter.mpr ⟨mem_univ _, fun j => ⟨(r.count j).symm, ?_⟩⟩
  by_cases hj : j ∈ pref idx t
  · exact hp j hj
  · simp [r.unused j hj]

theorem Description.endpoint_bounds (r : Description ω B T L t h idx pos a e V)
    (hh : 0 < h) {j : Index n k} (hj : j ∈ pref idx t) :
    a j ≤ t ∧ (Ioc 0 (a j)).image pos ⊆ V j ∧ (V j).card = T.card + a j := by
  rw [r.pool j hj]
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  rw [r.endpoint i hi]
  have ha := (batch_bounds hh hi).2.1
  exact ⟨ha, subset_union_right, r.ordered.allowance_card ha⟩

theorem Description.padding_zero (r : Description ω B T L t h idx pos a e V)
    (hh : 0 < h) {i : ℕ} (hi : i ∈ Ioc 0 t) (hp : (outside B T).card < i) :
    e (idx i) = 0 := by
  rw [r.count, r.pool _ (mem_image_of_mem _ hi), r.endpoint i hi]
  apply card_eq_zero.mpr
  apply sdiff_eq_empty_iff_subset.mpr
  exact (r.ordered.padding hi hp).trans (union_subset_union (Finset.Subset.refl _)
    (pref_mono pos ((Nat.sub_le _ _).trans (batch_bounds hh hi).1)))

private theorem describe (o : Ordered B T t (fun i => drawClause (ω (idx i))) pos)
    (hh : 0 < h) (ht : t ≤ L) (hb : B.card ≤ 2*L) :
    ∃ a e V, Description ω B T L t h idx pos a e V := by
  have inj : Set.InjOn idx ↑(Ioc 0 t) := fun _ hi _ hj he =>
    o.distinct hi hj (congrArg (fun j => drawClause (ω j)) he)
  let a (j) := batchEnd t h (Function.invFunOn idx ↑(Ioc 0 t) j)
  let V (j) := if j ∈ pref idx t then T ∪ pref pos (a j) else univ
  let e (j) := ((ω j).1.val \ V j).card
  have ha (i) (hi : i ∈ Ioc 0 t) : a (idx i) = batchEnd t h i := by
    unfold a
    rw [inj.leftInvOn_invFunOn hi]
  have he (i) (hi : i ∈ Ioc 0 t) : e (idx i) ≤
      ((drawClause (ω (idx i))).vars ∩ (outside B T \ pref pos (i-1))).card := by
    unfold e V
    rw [ite_eq_left (show idx i ∈ pref idx t from mem_image_of_mem idx hi), ha i hi]
    exact card_le_card (o.residual ((Nat.sub_le _ _).trans (batch_bounds hh hi).1))
  obtain ⟨hl, hx⟩ := o.sums (fun i => e (idx i)) he le_rfl
  have hpot := (potential_bounds B (outside B T \ pref pos t)).2
  have hb' : (B.card : ℝ) ≤ 2*L := by exact_mod_cast hb
  have ht' : (t : ℝ) ≤ L := by exact_mod_cast ht
  refine ⟨a, e, V, o, inj, ha, fun _ hj => ite_eq_left hj, fun _ hj => ite_eq_right hj,
    fun _ => rfl, ?_, ?_⟩
  · rw [pref, sum_image inj]
    exact_mod_cast (show (∑ i ∈ Ioc 0 t, (e (idx i) : ℝ)) ≤ 840*L by linarith)
  · rw [pref, sum_image inj]
    linarith [Nat.cast_nonneg (α := ℝ) L]

/-- Any lean witness in the medium size range supplies the records in (4.1).
    Draw representatives need only be chosen once, even if the sample has duplicates. -/
theorem lean_medium_records (hn : 0 < n) (hh : 0 < h) (ht : t ≤ L) (room : d+t ≤ n)
    (bad : LeanMedium (formula ω) L d) :
    ∃ B ⊆ formula ω, L < B.card ∧ B.card ≤ 2*L ∧
      ∃ T : Finset (Fin n), T.card = d ∧ ¬ Removable B T ∧
      ∃ idx pos a e V, Description ω B T L t h idx pos a e V := by
  obtain ⟨B, hb, hl, hu, T, hd, lean⟩ := bad
  obtain ⟨row, pos, o⟩ := ordered_exists hn lean (ht.trans_lt hl) (by omega)
  choose idx hidx using fun i => mem_formula.mp (hb (o.rows i))
  have heq : (fun i => drawClause (ω (idx i))) = row := funext hidx
  refine ⟨B, hb, hl, hu, T, hd, lean, idx, pos, describe ?_ hh ht hu⟩
  rwa [heq]

end ProofComplexity.Records
