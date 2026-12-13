module
public import ProofComplexity.Batches

/-! Recover the cut data from the charged triple (T,V,e). No order within
    any batch is recorded. -/

@[expose] public section
namespace ProofComplexity.Records
open Finset
open scoped Classical

variable {n k L d t h m : ℕ} {B : Finset (Clause (Fin n))} {T : Finset (Fin n)}
    {ω : Sample n k} {idx : ℕ → Index n k} {pos : ℕ → Fin n}
    {a e : Index n k → ℕ} {V : Index n k → Finset (Fin n)}

def rowsAt (d : ℕ) (V : Index n k → Finset (Fin n)) (m : ℕ) :=
  univ.filter fun j => (V j).card ≤ d+m

def varsAt (T : Finset (Fin n)) (V : Index n k → Finset (Fin n)) (m : ℕ) :=
  (rowsAt T.card V m).biUnion V \ T

private theorem end_le (hh : 0 < h) (hm : m = t ∨ h ∣ m)
    {i : ℕ} (hi : i ∈ Ioc 0 t) (him : i ≤ m) : batchEnd t h i ≤ m := by
  rcases hm with rfl|⟨b,rfl⟩
  · exact (batch_bounds hh hi).2.1
  have hb := (Nat.div_lt_iff_lt_mul hh).mpr
    (show i-1 < b*h by rw [Nat.mul_comm]; have := (mem_Ioc.mp hi).1; omega)
  exact (min_le_right _ _).trans (Nat.mul_le_mul_left h hb)

theorem Description.recover_rows (r : Description ω B T L t h idx pos a e V)
    (hh : 0 < h) (hn : T.card+t < n) (ht : m ≤ t) (hm : m = t ∨ h ∣ m) :
    rowsAt T.card V m = pref idx m := by
  ext j
  simp only [rowsAt, mem_filter, mem_univ, true_and]
  by_cases hj : j ∈ pref idx t
  · rw [(r.endpoint_bounds hh hj).2.2, Nat.add_le_add_iff_left]
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      rw [r.endpoint i hi] at he
      exact mem_image_of_mem _ (mem_Ioc.mpr
        ⟨(mem_Ioc.mp hi).1, (batch_bounds hh hi).1.trans he⟩)
    · intro he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      have hi' := Ioc_subset_Ioc_right ht hi
      rw [r.endpoint i hi']
      exact end_le hh hm hi' (mem_Ioc.mp hi).2
  · rw [r.unused _ hj, card_univ, Fintype.card_fin]
    exact iff_of_false (by omega) (fun h => hj (pref_mono idx ht h))

theorem Description.recover_vars (r : Description ω B T L t h idx pos a e V)
    (hh : 0 < h) (hn : T.card+t < n) (ht : m ≤ t) (hm : m = t ∨ h ∣ m) :
    varsAt T V m = pref pos m := by
  rw [varsAt, r.recover_rows hh hn ht hm]
  ext x
  constructor
  · intro hx
    obtain ⟨hx, hout⟩ := mem_sdiff.mp hx
    obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hx
    have hj' := pref_mono idx ht hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have hi' := Ioc_subset_Ioc_right ht hi
    rw [r.pool _ hj', r.endpoint _ hi'] at hv
    exact pref_mono pos (end_le hh hm hi' (mem_Ioc.mp hi).2) ((mem_union.mp hv).resolve_left hout)
  · intro hx
    have hd := disjoint_right.mp r.ordered.avoid (pref_mono pos ht hx)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := Ioc_subset_Ioc_right ht hi
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_, mem_image_of_mem idx hi, ?_⟩, hd⟩
    rw [r.pool _ (mem_image_of_mem idx hi'), r.endpoint _ hi']
    exact mem_union_right _ (mem_image_of_mem pos (mem_Ioc.mpr
      ⟨(mem_Ioc.mp hi).1,(batch_bounds hh hi').1⟩))

theorem Description.recover_endpoint (r : Description ω B T L t h idx pos a e V)
    (hh : 0 < h) {j : Index n k} (hj : j ∈ pref idx t) :
    (V j).card - T.card = a j := by
  rw [(r.endpoint_bounds hh hj).2.2, Nat.add_sub_cancel_left]

end ProofComplexity.Records
