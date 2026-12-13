module

public import ProofComplexity.Records
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset

/-! Unordered variable and index batches and one exception vector, Round 13 §4. -/

@[expose] public section
namespace ProofComplexity.Records
open Finset
open scoped Classical

variable {n k L d t h : ℕ}

/-- Batches are numbered from zero and their positions from one. -/
def batch (t h i : ℕ) := Ioc (i*h) (min t ((i+1)*h))

theorem card_batch (t h i : ℕ) : (batch t h i).card = min h (t-i*h) := by
  rw [batch, Nat.card_Ioc, Nat.succ_mul]
  omega

theorem batch_subset (t h i : ℕ) : batch t h i ⊆ Ioc 0 t := by
  exact Ioc_subset_Ioc (Nat.zero_le _) (min_le_left _ _)

private theorem batch_index {i j : ℕ} (hj : j ∈ batch t h i) : (j-1)/h = i := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hj
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem batch_end {i j : ℕ} (_hh : 0 < h) (hj : j ∈ batch t h i) :
    batchEnd t h j = min t ((i+1)*h) := by
  rw [batchEnd, batch_index hj, Nat.mul_comm h]

theorem batch_disjoint (t h : ℕ) : Pairwise (fun i j => Disjoint (batch t h i) (batch t h j)) := by
  intro i j hij
  exact disjoint_left.mpr fun _ hi hj => hij ((batch_index hi).symm.trans (batch_index hj))

theorem batch_cover (hh : 0 < h) : (range ((t+h-1)/h)).biUnion (batch t h) = Ioc 0 t := by
  apply Subset.antisymm (biUnion_subset.mpr fun i _ => batch_subset t h i)
  intro j hj
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
  have h1 := Nat.div_mul_le_self (j-1) h
  have h2 := Nat.lt_mul_div_succ (j-1) hh
  rw [Nat.mul_comm h] at h2
  exact mem_biUnion.mpr ⟨(j-1)/h, mem_range.mpr ((Nat.lt_div_iff_mul_lt hh).mpr (by omega)),
    mem_Ioc.mpr (by omega)⟩

abbrev Initial (n k : ℕ) := (Index n k → Finset (Fin n)) × (Index n k → ℕ)

/-- The universe for the union bound contains every realisable pair of allowances and counts.
    Existence of this witness is not imposed on samples tested against a fixed pair. -/
noncomputable def initial (n k L d t h : ℕ) : Finset (Initial n k) :=
  (univ ×ˢ Fintype.piFinset (fun _ => range (k+1))).filter fun u =>
    ∃ ω B, ∃ T : Finset (Fin n), ∃ idx pos a, T.card = d ∧ Description ω B T L t h idx pos a u.2 u.1

theorem mem_initial {u : Initial n k} : u ∈ initial n k L d t h ↔
    ∃ ω B, ∃ T : Finset (Fin n), ∃ idx pos a, T.card = d ∧ Description ω B T L t h idx pos a u.2 u.1 := by
  refine ⟨fun hu => (mem_filter.mp hu).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  obtain ⟨ω, B, T, idx, pos, a, _, r⟩ := h
  exact mem_product.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr
    fun j => mem_range.mpr (Nat.lt_succ_of_le (r.count_le j))⟩

private abbrev Code (n k t h : ℕ) := Finset (Fin n) ×
  ((i : Fin ((t+h-1)/h)) → Support n (min h (t-i.val*h)) × Support (n*2^k) (min h (t-i.val*h)))

private theorem card_code : Fintype.card (Code n k t h) =
    2^n * ∏ i ∈ range ((t+h-1)/h), n.choose (min h (t-i*h)) * (n*2^k).choose (min h (t-i*h)) := by
  simp only [Code, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
    Fintype.card_pi, card_support]
  rw [← Fin.prod_univ_eq_prod_range]

private def selected (c : Code n k t h) := univ.biUnion fun i => (c.2 i).2.val

/-- Only the sets in completed batches determine an allowance. No pairing of
    individual positions with indices inside a batch is part of the code. -/
private def Fits (L : ℕ) (c : Code n k t h) (u : Initial n k) : Prop :=
  (selected c).card = t ∧ (∑ j ∈ selected c, u.2 j) ≤ 840*L ∧
  (∀ j ∉ selected c, u.1 j = univ ∧ u.2 j = 0) ∧
  ∀ i, ∀ j ∈ (c.2 i).2.val,
    u.1 j = c.1 ∪ (univ.filter (· ≤ i)).biUnion (fun b => (c.2 b).1.val)

private def encode {N : ℕ} {f : ℕ → Fin N} (inj : Set.InjOn f ↑(Ioc 0 t)) (h i : ℕ) :
    Support N (min h (t-i*h)) :=
  ⟨(batch t h i).image f, by
    rw [card_image_of_injOn (inj.mono (coe_subset.mpr (batch_subset t h i))), card_batch]⟩

private theorem encode_prefix {N : ℕ} {f : ℕ → Fin N} (inj : Set.InjOn f ↑(Ioc 0 t))
    (hh : 0 < h) (i : Fin ((t+h-1)/h)) :
    (univ.filter (· ≤ i)).biUnion (fun b => (encode inj h b.val).val) =
      pref f (min t ((i.val+1)*h)) := by
  ext v
  constructor
  · intro hv
    obtain ⟨b, hb, hv⟩ := mem_biUnion.mp hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    have hbi : b.val ≤ i.val := (mem_filter.mp hb).2
    have := Nat.mul_le_mul_right h (Nat.add_le_add_right hbi 1)
    obtain ⟨_,_⟩ := mem_Ioc.mp hj
    exact mem_image_of_mem f (mem_Ioc.mpr (by omega))
  · intro hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
    have hb : (j-1)/h < i.val+1 := (Nat.div_lt_iff_lt_mul hh).mpr (by omega)
    let b : Fin ((t+h-1)/h) := ⟨(j-1)/h, hb.trans_le i.isLt⟩
    refine mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, Nat.le_of_lt_succ hb⟩,
      mem_image_of_mem f ?_⟩
    have h1 := Nat.div_mul_le_self (j-1) h
    have h2 := Nat.lt_mul_div_succ (j-1) hh
    rw [Nat.mul_comm h] at h2
    exact mem_Ioc.mpr (by dsimp [b]; omega)

private theorem exists_code (hh : 0 < h) {u : Initial n k} {ω : Sample n k}
    {B : Finset (Clause (Fin n))} {T : Finset (Fin n)} {idx : ℕ → Index n k}
    {pos : ℕ → Fin n} {a : Index n k → ℕ}
    (r : Description ω B T L t h idx pos a u.2 u.1) :
    ∃ c : Code n k t h, c.1 = T ∧ Fits L c u := by
  let c : Code n k t h :=
    ⟨T, fun i => (encode r.ordered.injective h i.val, encode r.distinct h i.val)⟩
  have hs : selected c = pref idx t := by
    ext j
    constructor
    · intro hj
      obtain ⟨b, _, hj⟩ := mem_biUnion.mp hj
      exact image_mono idx (batch_subset t h b.val) hj
    · intro hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      rw [← batch_cover hh] at hi
      obtain ⟨b, hb, hi⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨⟨b, mem_range.mp hb⟩, mem_univ _, mem_image_of_mem idx hi⟩
  refine ⟨c, rfl, ?_⟩
  unfold Fits
  rw [hs]
  refine ⟨pref_card r.distinct le_rfl, r.linear, fun j hj => ⟨r.unused j hj, ?_⟩, ?_⟩
  · simp [r.count j, r.unused j hj]
  · intro i j hj
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
    have hbt := batch_subset t h i.val hb
    rw [r.pool _ (mem_image_of_mem idx hbt), r.endpoint b hbt, batch_end hh hb]
    exact congrArg (T ∪ ·) (encode_prefix r.ordered.injective hh i).symm

/-- The extra symbol stores the unused exception budget. -/
private theorem card_fits (c : Code n k t h) (A : Finset (Initial n k))
    (H : ∀ u ∈ A, Fits L c u) : A.card ≤ (840*L+t).choose (840*L) := by
  obtain he | ⟨u, hu⟩ := A.eq_empty_or_nonempty
  · simp [he]
  let S := selected c
  have hs : S.card = t := (H u hu).1
  let counts (x : ↥A) : {f : Option ↥S → ℕ // ∑ i, f i = 840*L} :=
    ⟨fun i => match i with
      | none => 840*L - ∑ j ∈ S, x.val.2 j
      | some j => x.val.2 j.val, by
      rw [Fintype.sum_option]
      change (840*L - ∑ j ∈ S, x.val.2 j) + (∑ j : ↥S, x.val.2 j.val) = 840*L
      rw [← sum_subtype S (fun _ => Iff.rfl) x.val.2]
      exact Nat.sub_add_cancel (H x.val x.property).2.1⟩
  have inj : Function.Injective counts := by
    intro x y hxy
    have hx := H x.val x.property
    have hy := H y.val y.property
    apply Subtype.ext
    apply Prod.ext
    · funext j
      by_cases hj : j ∈ selected c
      · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hj
        exact (hx.2.2.2 i j hi).trans (hy.2.2.2 i j hi).symm
      · exact (hx.2.2.1 j hj).1.trans (hy.2.2.1 j hj).1.symm
    · funext j
      by_cases hj : j ∈ selected c
      · exact congrArg (fun z => z.val (some ⟨j,hj⟩)) hxy
      · exact (hx.2.2.1 j hj).2.trans (hy.2.2.1 j hj).2.symm
  have e := (Sym.equivNatSumOfFintype (Option ↥S) (840*L)).symm
  have bound := Fintype.card_le_of_injective (e ∘ counts) (e.injective.comp inj)
  rw [Fintype.card_coe, Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_coe, hs,
    show t + 1 + 840*L - 1 = 840*L+t by omega] at bound
  exact bound

/-- Retain T separately. This distinguishes the first variable batch from T
    even when the two give the same combined allowance. -/
noncomputable def detailed (n k L d t h : ℕ) : Finset (Initial n k × Finset (Fin n)) :=
  (initial n k L d t h ×ˢ univ).filter fun u =>
    ∃ ω B idx pos a, u.2.card = d ∧ Description ω B u.2 L t h idx pos a u.1.2 u.1.1

theorem mem_detailed {u : Initial n k × Finset (Fin n)} : u ∈ detailed n k L d t h ↔
    ∃ ω B idx pos a, u.2.card = d ∧ Description ω B u.2 L t h idx pos a u.1.2 u.1.1 := by
  refine ⟨fun hu => (mem_filter.mp hu).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  obtain ⟨ω, B, idx, pos, a, hd, r⟩ := h
  exact mem_product.mpr ⟨mem_initial.mpr ⟨ω,B,u.2,idx,pos,a,hd,r⟩, mem_univ _⟩

theorem card_detailed (hh : 0 < h) :
    (detailed n k L d t h).card ≤ 2^n * (840*L+t).choose (840*L) *
      ∏ i ∈ range ((t+h-1)/h), n.choose (min h (t-i*h)) * (n*2^k).choose (min h (t-i*h)) := by
  let A (c : Code n k t h) := (initial n k L d t h).filter (Fits L c)
  let Z (c : Code n k t h) := (A c).image fun x => (x,c.1)
  have cover : detailed n k L d t h ⊆ univ.biUnion Z := by
    intro u hu
    obtain ⟨ω,B,idx,pos,a,hd,r⟩ := mem_detailed.mp hu
    obtain ⟨c, he, hc⟩ := exists_code (u := u.1) hh r
    exact mem_biUnion.mpr ⟨c, mem_univ _, mem_image.mpr ⟨u.1, mem_filter.mpr
      ⟨mem_initial.mpr ⟨ω,B,u.2,idx,pos,a,hd,r⟩, hc⟩, Prod.ext rfl he⟩⟩
  refine ((card_le_card cover).trans card_biUnion_le).trans ?_
  refine (sum_le_card_nsmul _ _ ((840*L+t).choose (840*L)) (fun c _ =>
    card_image_le.trans (card_fits c (A c) fun _ hu => (mem_filter.mp hu).2))).trans_eq ?_
  rw [card_univ, card_code, smul_eq_mul, mul_right_comm]

theorem card_initial_choose (hh : 0 < h) :
    (initial n k L d t h).card ≤ 2^n * (840*L+t).choose (840*L) *
      ∏ i ∈ range ((t+h-1)/h), n.choose (min h (t-i*h)) * (n*2^k).choose (min h (t-i*h)) := by
  refine le_trans ?_ (card_detailed (n := n) (k := k) (d := d) (L := L) (t := t) hh)
  refine le_trans ?_ (card_image_le (f := Prod.fst))
  apply card_le_card
  intro u hu
  obtain ⟨ω,B,T,idx,pos,a,hd,r⟩ := mem_initial.mp hu
  exact mem_image.mpr ⟨(u,T),mem_detailed.mpr ⟨ω,B,idx,pos,a,hd,r⟩,rfl⟩

theorem card_initial (hh : 0 < h) :
    (initial n k L d t h).card ≤ 2^n * 2^(840*L+t) *
      ∏ i ∈ range ((t+h-1)/h), n.choose (min h (t-i*h)) * (n*2^k).choose (min h (t-i*h)) :=
  (card_initial_choose hh).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)))

end ProofComplexity.Records
