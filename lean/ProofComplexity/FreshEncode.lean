module
public import ProofComplexity.Fresh
public import ProofComplexity.Transition

/-! Round 13 §5, fresh indices. Encode differences at fixed spaced cuts,
    grouping shared draws by their distinct set. -/

@[expose] public section
namespace ProofComplexity.Records
open Finset Real Cut
open scoped Classical

variable {n k d t h H P l L q m r : ℕ} {W x : ℝ} {u : Entry n k} {J : Finset ℕ}

def Entry.freshAt (u : Entry n k) (d t H l : ℕ) (ω : Sample n k) (b : ℕ) : Prop :=
  ∃ U : Finset (Fin n), U.card = d+b*H+l ∧
    ((u.T ∪ varsAt u.T u.V (b*H)) \ U).card ≤ 4*l ∧
    (U \ (u.T ∪ varsAt u.T u.V (b*H))).card ≤ 5*l ∧
    ∃ S : Finset (Index n k), S.card = ⌈(l:ℝ)/4⌉₊ ∧
      ∀ j ∈ S, j ∉ rowsAt u.T.card u.V t ∧ (((ω j).1.val \ U).card:ℝ) ≤ 20*log k

def Entry.manyFresh (u : Entry n k) (d t H P l : ℕ) (W x : ℝ) (ω : Sample n k) : Prop :=
  ∃ J ⊆ cuts t H P, W ≤ (J.card:ℝ)*l*x^4 ∧ ∀ b ∈ J, u.freshAt d t H l ω b

namespace FreshList

abbrev Tag (n k : ℕ) (J : Finset ℕ) :=
  ↥J → Finset (Index n k) × Finset (Fin n) × Finset (Fin n)

def tags (J : Finset ℕ) (S : Finset (Index n k)) (m l : ℕ) : Finset (Tag n k J) :=
  Fintype.piFinset fun _ => S.powersetCard m ×ˢ changes n (4*l) ×ˢ changes n (5*l)

def count (n q m l b : ℕ) :=
  (q.choose m * ((changes n (4*l)).card * (changes n (5*l)).card))^b

private theorem card_tags (S : Finset (Index n k)) :
    (tags J S m l).card = count n S.card m l J.card := by
  rw [tags, Fintype.card_piFinset]
  simp only [card_product, card_powersetCard, prod_const, card_univ, Fintype.card_coe, count]

def marks (z : Tag n k J) : Finset (Mark (Row n k)) :=
  univ.biUnion fun b : ↥J => {b.val} ×ˢ (z b).1

private theorem mem_marks {z : Tag n k J} {a : Mark (Row n k)} :
    a ∈ marks z ↔ ∃ b : ↥J, a.1 = b.val ∧ a.2 ∈ (z b).1 := by
  simp only [marks, mem_biUnion, mem_univ, true_and, mem_product, mem_singleton]

private theorem marks_card {z : Tag n k J} (hz : z ∈ tags J univ m l) :
    (marks z).card = J.card*m := by
  have hd : (↑(univ : Finset ↥J) : Set ↥J).PairwiseDisjoint
      (fun b : ↥J => ({b.val} : Finset ℕ) ×ˢ (z b).1) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun a ha hb => hij (Subtype.ext ?_)
    exact (mem_singleton.mp (mem_product.mp ha).1).symm.trans
      (mem_singleton.mp (mem_product.mp hb).1)
  rw [marks, card_biUnion hd]
  have h (b : ↥J) : (z b).1.card = m :=
    (mem_powersetCard.mp (mem_product.mp (Fintype.mem_piFinset.mp hz b)).1).2
  simp [h]

def support (u : Entry n k) (H : ℕ) (z : Tag n k J) (b : ℕ) :=
  if hb : b ∈ J then
    ((u.T ∪ varsAt u.T u.V (b*H)) \ (z ⟨b,hb⟩).2.1) ∪ (z ⟨b,hb⟩).2.2
  else ∅

noncomputable def fixed (u : Entry n k) (d t l H P m q : ℕ) (J : Finset ℕ) :=
  (tags (n := n) (k := k) J univ m l).filter fun z =>
    Fresh (marks z) u.V u.e (support u H z) d t l H P ∧
    ((marks z).image Prod.snd).card = q

private theorem fixed_cost (S : Finset (Index n k)) (hS : S.card = q) :
    ((fixed u d t l H P m q J).filter (fun z => (marks z).image Prod.snd = S)).card ≤
      count n q m l J.card := by
  rw [← hS, ← card_tags (J := J)]
  apply card_le_card
  intro z hz
  obtain ⟨hmem, eq⟩ := mem_filter.mp hz
  apply Fintype.mem_piFinset.mpr
  intro b
  obtain ⟨h1, h2⟩ := mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hmem).1 b)
  refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_, (mem_powersetCard.mp h1).2⟩, h2⟩
  intro j hj
  rw [← eq]
  exact mem_image.mpr ⟨(b.val,j), mem_marks.mpr ⟨b,rfl,hj⟩, rfl⟩

noncomputable def event (u : Entry n k) (d t l H P m q r : ℕ) (J : Finset ℕ) :=
  (fixed u d t l H P m q J).biUnion fun z =>
    freshTest u.V u.pool u.e (marks z) (support u H z) r

theorem event_card (he : ∀ j, u.e j ≤ k) (hn : 0 < n) (hr : r ≤ k) (hq : 0 < q) :
    ((event u d t l H P m q r J).card : ℝ) ≤
      (rowSamples u.V u.pool u.e).card * (count n q m l J.card:ℝ) *
        (exp 1*n/q*(k.choose r * (2*exp 1)^r))^q * exp (-(↑(J.card*m:ℕ):ℝ)*k*P/n) := by
  exact fresh_family (fixed u d t l H P m q J) marks (support u H) u.pool he hn hr hq
    (fun _ hz => (mem_filter.mp hz).2.1) (fun _ hz => marks_card (mem_filter.mp hz).1)
    (fun _ hz => (mem_filter.mp hz).2.2) (fun _ hS => fixed_cost _ hS)

theorem event_cover (v : u.Valid L d t h) (hh : 0 < h) (hH : 0 < H) (hp : l ≤ P)
    (half : 2*(d+t) ≤ n) (hn : 0 < n) (hJ : J ⊆ cuts t H P)
    (gap : ∀ i ∈ J, ∀ j ∈ J, i < j → i*H+P ≤ j*H)
    (hm : m = ⌈(l:ℝ)/4⌉₊) (hy : 0 < J.card*m)
    {ω : Sample n k} (hs : ω ∈ rowSamples u.V u.pool u.e)
    (hω : ∀ b ∈ J, u.freshAt d t H l ω b) :
    ω ∈ (Ioc 0 (J.card*m)).biUnion (fun q => event u d t l H P m q ⌊20*log k⌋₊ J) := by
  obtain ⟨ω', B, idx, pos, a, hd, r⟩ := mem_detailed.mp v.1
  have hn' : u.T.card+t < n := by change u.T.card = d at hd; omega
  have free (j) (hj : j ∉ rowsAt u.T.card u.V t) : u.V j = univ ∧ u.e j = 0 := by
    rw [r.recover_rows hh hn' le_rfl (.inl rfl)] at hj
    have hu : u.V j = univ := r.unused _ hj
    have hr : u.e j = ((ω' j).1.val \ u.V j).card := r.count j
    exact ⟨hu, by simp [hr, hu]⟩
  let C (b : ↥J) := u.T ∪ varsAt u.T u.V (b.val*H)
  choose U hsz hdel hadd S hc hg using fun b : ↥J => hω b.val b.property
  let z : Tag n k J := fun b => (S b, C b \ U b, U b \ C b)
  have ht : z ∈ tags J univ m l := by
    refine Fintype.mem_piFinset.mpr fun b => mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, (hc b).trans hm.symm⟩, mem_product.mpr
        ⟨mem_changes.mpr (hdel b), mem_changes.mpr (hadd b)⟩⟩
  have eq (b : ↥J) : support u H z b.val = U b := by
    rw [support, dite_eq_left b.property]
    change (C b \ (C b \ U b)) ∪ (U b \ C b) = U b
    ext
    simp only [mem_sdiff, mem_union]
    tauto
  have hvalid : Fresh (marks z) u.V u.e (support u H z) d t l H P := by
    refine ⟨?_, ?_, ?_, ?_, half, hp⟩
    · intro m' hm'
      obtain ⟨b, _, hj⟩ := mem_marks.mp hm'
      exact free _ (hg b _ hj).1
    · intro m' hm'
      obtain ⟨b, hb, _⟩ := mem_marks.mp hm'
      rw [hb, eq]
      exact (hsz b).le
    · intro m' hm'
      obtain ⟨b, hb, _⟩ := mem_marks.mp hm'
      rw [hb]
      exact cut_end hH (hJ b.property)
    · intro i hi j hj _ hij
      obtain ⟨b, hb, _⟩ := mem_marks.mp hi
      obtain ⟨c, hc, _⟩ := mem_marks.mp hj
      rw [hb,hc] at hij ⊢
      exact gap _ b.property _ c.property hij
  let q := ((marks z).image Prod.snd).card
  have hy' : 0 < (marks z).card := by rwa [marks_card ht]
  have hq : q ∈ Ioc 0 (J.card*m) := mem_Ioc.mpr
    ⟨card_pos.mpr (image_nonempty.mpr (card_pos.mp hy')), card_image_le.trans_eq (marks_card ht)⟩
  refine mem_biUnion.mpr ⟨q, hq, mem_biUnion.mpr ⟨z, mem_filter.mpr
    ⟨ht, hvalid, rfl⟩, mem_filter.mpr ⟨hs, ?_⟩⟩⟩
  intro a ha
  obtain ⟨b, hb, hj⟩ := mem_marks.mp ha
  rw [hb, eq]
  exact Nat.le_floor (hg b _ hj).2

/-- Thin on cut numbers, before choosing any of their witnesses. -/
theorem thin_cuts (J : Finset ℕ) (hH : 0 < H) (hp : H ≤ P) :
    ∃ T ⊆ J, J.card * H ≤ 2 * P * T.card ∧
      ∀ i ∈ T, ∀ j ∈ T, i < j → i*H + P ≤ j*H := by
  obtain ⟨S, hsub, hc, _, hg⟩ := thin_fresh (J ×ˢ {()}) hH hp
  refine ⟨S.image Prod.fst, fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    exact (mem_product.mp (hsub ha)).1
  · rw [card_image_of_injective _ (fun a b h => Prod.ext h (Subsingleton.elim _ _))]
    simpa using hc
  · intro i hi j hj hij
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
    exact hg a ha b hb hij

end FreshList
end ProofComplexity.Records
