module
public import ProofComplexity.FarMarks
public import ProofComplexity.FarCount

/-! A code for the tests of all retained distant marks. Each cut pays
    only for the added variables in its own distance window. -/
@[expose] public section
namespace ProofComplexity.Records.Entry
open Finset Real Cut
open scoped Classical

variable {n k h t L H P l G b : ℕ} {W : ℝ} {u : Entry n k}
    {idx : ℕ → Index n k} {pos : ℕ → Fin n} {a : Index n k → ℕ}
    {F : Finset (Clause (Fin n))} {w : Sample n k} {R : Finset (Tag n k)}
    {Y : ℕ → Finset (Fin n)}

def slots {ι : Type} [DecidableEq ι] (f : ℕ → ι) (H D b : ℕ) :=
  (Ioc (b*H) (b*H+2*D)).image f

abbrev Book (n k t : ℕ) := Fin (t+1) → Plan n k

noncomputable def books (idx : ℕ → Index n k) (pos : ℕ → Fin n) (t H P l G : ℕ) (W : ℝ) :=
  Fintype.piFinset fun i : Fin (t+1) =>
    let D := 2^i.val*G
    plans (cuts t H P) (slots idx H D) (slots pos H D) l D W

theorem books_card (hl : 0 < l) (hlH : l ≤ H) (hg : H ≤ G) (ht : (t:ℝ) ≤ W) :
    ((books idx pos t H P l G W).card:ℝ) ≤ exp (80*W) := by
  have hc : ((cuts t H P).card:ℝ)*l ≤ W := by
    rw [cuts, Nat.card_Ioc, Nat.sub_zero]
    have h := (Nat.mul_le_mul_left ((t-2*P)/H) hlH).trans
      ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _))
    exact le_trans (by exact_mod_cast h) ht
  have hs {ι : Type} [DecidableEq ι] (f : ℕ → ι) (D b : ℕ) :
      (slots f H D b).card ≤ 2*D :=
    card_image_le.trans (by rw [Nat.card_Ioc, Nat.add_sub_cancel_left])
  rw [books, Fintype.card_piFinset, Nat.cast_prod]
  refine le_trans (b := ∏ i : Fin (t+1), exp (20*W*(3/4)^i.val)) ?_ ?_
  · refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    exact plans_card hl ((hlH.trans hg).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (Nat.mul_le_mul_left _ (hlH.trans hg)) hc (fun b _ => hs _ _ _) (fun b _ => hs _ _ _)
  · rw [← exp_sum, ← mul_sum, Fin.sum_univ_eq_sum_range (fun i => (3/4:ℝ)^i)]
    have h := geom_sum_mul_neg ((3:ℝ)/4) (t+1)
    have ha : (∑ i ∈ range (t+1), (3/4:ℝ)^i) ≤ 4 := by
      linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (t+1)]
    have hw := (Nat.cast_nonneg (α := ℝ) t).trans ht
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left ha hw])

private def sliceRows (u : Entry n k) (H G : ℕ) (R : Finset (Tag n k)) (i b : ℕ) :=
  (R.filter fun m => m.1 = b ∧ u.level H G m = i).image Prod.snd

private theorem slice_mem {i : ℕ} {j : Index n k} :
    j ∈ u.sliceRows H G R i b ↔ (b,j) ∈ R ∧ u.level H G (b,j) = i := by
  simp [sliceRows]

private def encodeFar (u : Entry n k) (H G t : ℕ) (pos : ℕ → Fin n)
    (R : Finset (Tag n k)) (Y : ℕ → Finset (Fin n)) : Book n k t :=
  fun i b =>
    let S := u.sliceRows H G R i.val b
    (S, if S.Nonempty then slots pos H (2^i.val*G) b ∩ Y b else ∅)

def lookupFar (u : Entry n k) (H G : ℕ) (f : Book n k t) (m : Tag n k) :=
  if hi : u.level H G m < t+1 then f ⟨_,hi⟩ m.1 else (∅,∅)

def decodeFar (u : Entry n k) (h H P G : ℕ) (pos : ℕ → Fin n) (f : Book n k t) :=
  let M := (cuts t H P ×ˢ (univ : Finset (Index n k))).filter fun m =>
    m.2 ∈ (u.lookupFar H G f m).1
  tests M fun m => u.windows pos h H G m \
    (u.T ∪ varsAt u.T u.V (m.1*H) ∪ (u.lookupFar H G f m).2)

private theorem Far.end_le (z : u.Far t H P l G R)
    (r : Description w F u.T L t h idx pos a u.e u.V)
    (hn : u.T.card+t<n) (hh : 0<h) {m : Tag n k} (hm : m ∈ R) :
    u.endpoint m.2 ≤ t := by
  have hj := (z.main m hm).1
  rw [r.recover_rows hh hn le_rfl (.inl rfl)] at hj
  rw [endpoint,r.recover_endpoint hh hj]
  exact (r.endpoint_bounds hh hj).1

private theorem Far.encode_mem (z : u.Far t H P l G R)
    (r : Description w F u.T L t h idx pos a u.e u.V)
    (hn : u.T.card+t<n) (hh : 0<h) (hH : 0<H) (align : h ∣ H) (hg : H ≤ G)
    (hy : ∀ b ∈ cuts t H P, (Y b).card ≤ 5*l) (ht : (t:ℝ) ≤ W) :
    u.encodeFar H G t pos R Y ∈ books idx pos t H P l G W := by
  apply Fintype.mem_piFinset.mpr
  intro i
  let D := 2^i.val*G
  have hD : H ≤ D := hg.trans (Nat.le_mul_of_pos_left _ (by positivity))
  let S := u.sliceRows H G R i.val
  let J := (cuts t H P).filter fun b => (S b).Nonempty
  have aux (b) (hb : b ∈ J) :
      b*H+D ≤ t ∧ ∃ m ∈ R, m.1 = b ∧ u.dist H G m = D := by
    obtain ⟨j,hj⟩ := (mem_filter.mp hb).2
    obtain ⟨hm,he⟩ := slice_mem.mp hj
    have hd : u.dist H G (b,j) = D := by rw [dist,he]
    exact ⟨by rw [← hd]; exact (z.window _ hm).1.trans (z.end_le r hn hh hm), _,hm,rfl,hd⟩
  have hs : J.card * D ≤ t := by
    obtain ⟨f,hf⟩ := z.residue
    refine card_spaced (fun b hb => (aux b hb).1) ?_
    intro b hb c hc hbc
    obtain ⟨m,hm,rfl,em⟩ := (aux b hb).2
    obtain ⟨j,hj,rfl,ej⟩ := (aux c hc).2
    have h1 := hf m hm
    have h2 := hf j hj
    rw [em] at h1
    rw [ej] at h2
    exact windows_separated hH hD hbc (h1.trans h2.symm)
  refine mem_plans (J := J) (filter_subset _ _) ((by exact_mod_cast hs :
      (J.card:ℝ) * D ≤ t).trans ht) ?_ ?_ ?_
  · intro b hb
    have hem : ¬(S b).Nonempty := by
      intro h
      obtain ⟨j,hj⟩ := h
      exact hb (mem_filter.mpr ⟨z.cut _ (slice_mem.mp hj).1, j,hj⟩)
    change (S b, if (S b).Nonempty then _ else _) = _
    rw [ite_eq_right hem,not_nonempty_iff_eq_empty.mp hem]
  · intro b hb
    change S b ⊆ _ ∧ (S b).card ≤ l
    constructor
    · intro j hj
      obtain ⟨hm,he⟩ := slice_mem.mp hj
      have hmain := (z.main _ hm).1
      rw [r.recover_rows hh hn le_rfl (.inl rfl)] at hmain
      have hwin := z.window _ hm
      rw [dist,he] at hwin
      change b*H + D ≤ u.endpoint j ∧ u.endpoint j < b*H+2*D at hwin
      rw [endpoint,r.recover_endpoint hh hmain] at hwin
      have hbt := (Nat.le_add_right _ _).trans (aux b hb).1
      have no : j ∉ pref idx (b*H) := fun hj' => by
        have := (r.mem_pref_iff hh (align.trans (Nat.dvd_mul_left H b)) hbt hmain).mp hj'
        omega
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hmain
      have hlo := lt_of_not_ge fun h => no
        (mem_image_of_mem idx (mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1,h⟩))
      have hhi := (batch_bounds hh hp).1.trans_eq (r.endpoint p hp).symm
      exact mem_image_of_mem idx (mem_Ioc.mpr ⟨hlo,hhi.trans hwin.2.le⟩)
    · refine card_image_le.trans ((card_le_card ?_).trans (z.count b))
      intro m hm
      obtain ⟨hm,hb,_⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hm,hb⟩
  · intro b hb
    have h := mem_filter.mp hb
    change (if (S b).Nonempty then slots pos H D b ∩ Y b else ∅) ⊆ _ ∧
      (if (S b).Nonempty then slots pos H D b ∩ Y b else ∅).card ≤ 5*l
    rw [ite_eq_left h.2]
    exact ⟨inter_subset_left, (card_le_card inter_subset_right).trans (hy b h.1)⟩

/-- Decoding recovers exactly the union of tested positions in every row.
    In particular no information about additions outside a window was needed. -/
theorem Far.encode (z : u.Far t H P l G R)
    (r : Description w F u.T L t h idx pos a u.e u.V)
    (hn : u.T.card+t<n) (hh : 0<h) (hH : 0<H) (align : h ∣ H) (hg : H ≤ G)
    (hy : ∀ b ∈ cuts t H P, (Y b).card ≤ 5*l) (ht : (t:ℝ) ≤ W) :
    ∃ f ∈ books idx pos t H P l G W, u.decodeFar h H P G pos f =
      tests R (fun m => u.windows pos h H G m \ u.restartSet H Y m.1) := by
  let f := u.encodeFar H G t pos R Y
  have lookup (m : Tag n k) :
      m.2 ∈ (u.lookupFar H G f m).1 ↔ m ∈ R := by
    rw [lookupFar]
    split
    next hi =>
      change m.2 ∈ u.sliceRows H G R (u.level H G m) m.1 ↔ _
      rw [slice_mem, Prod.mk.eta, and_iff_left rfl]
    next hi =>
      refine iff_of_false (notMem_empty _) fun hm => ?_
      have h1 := (z.window m hm).1.trans (z.end_le r hn hh hm)
      have h2 : u.level H G m < 2^u.level H G m := Nat.lt_two_pow_self
      have h3 : 2^u.level H G m ≤ u.dist H G m :=
        Nat.le_mul_of_pos_right _ (hH.trans_le hg)
      omega
  have decoded : ((cuts t H P ×ˢ (univ : Finset (Index n k))).filter fun m =>
      m.2 ∈ (u.lookupFar H G f m).1) = R := by
    ext m
    rw [mem_filter,lookup]
    exact and_iff_right_of_imp (fun h => mem_product.mpr ⟨z.cut _ h,mem_univ _⟩)
  refine ⟨f,z.encode_mem r hn hh hH align hg hy ht,?_⟩
  unfold decodeFar
  dsimp only
  rw [decoded]
  funext j
  apply biUnion_congr rfl
  intro m hm
  have hm' := (mem_filter.mp hm).1
  have hsub : u.windows pos h H G m ⊆ slots pos H (u.dist H G m) m.1 := by
    have hwin := z.window m hm'
    apply image_mono
    obtain ⟨hs,_⟩ := trimmed_bounds (B := u.dist H G m) (a := u.endpoint m.2) hh (by omega)
    exact hs.trans (Ioc_subset_Ioc (by omega) (by omega))
  have hslice : (u.sliceRows H G R (u.level H G m) m.1).Nonempty :=
    ⟨m.2, slice_mem.mpr ⟨hm',rfl⟩⟩
  have hlook : (u.lookupFar H G f m).2 = slots pos H (u.dist H G m) m.1 ∩ Y m.1 := by
    have hmem := (lookup m).mpr hm'
    rw [lookupFar] at hmem ⊢
    split
    next hi => exact ite_eq_left hslice
    next hi => rw [dite_eq_right hi] at hmem; exact (notMem_empty _ hmem).elim
  rw [hlook,restartSet]
  ext v
  by_cases hv : v ∈ u.windows pos h H G m
  · simp [hv,hsub hv]
  · simp [hv]

end ProofComplexity.Records.Entry
