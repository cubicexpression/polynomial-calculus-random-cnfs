module

public import ProofComplexity.Records

/-! Sparse retirement at a single scale, Round 13 §6. -/

@[expose] public section
namespace ProofComplexity.Records
open Finset
open scoped Classical

variable {ι σ : Type} [DecidableEq ι] [DecidableEq σ] {n k L t h H P l b : ℕ}

/-- A largest matching up to a prescribed size is either full or covers all edges. -/
private theorem capped_matching (var : ι → Finset σ) (A : Finset ι) (U : Finset σ) (q : ℕ) :
    ∃ S ⊆ A, ∃ Y ⊆ U, Matches var S Y ∧ S.card ≤ q ∧
      (S.card < q → ∀ j ∈ A \ S, var j ∩ U ⊆ Y) := by
  let M := (A.powerset ×ˢ U.powerset).filter fun p => Matches var p.1 p.2 ∧ p.1.card ≤ q
  have hempty : (∅, ∅) ∈ M := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_powerset.mpr (empty_subset _), mem_powerset.mpr (empty_subset _)⟩,
      Matches.empty _, Nat.zero_le _⟩
  obtain ⟨⟨S,Y⟩, hs, hmax⟩ := exists_max_image M (fun p => p.1.card) ⟨_, hempty⟩
  obtain ⟨hsub, hm, hq⟩ := mem_filter.mp hs
  have hS : S ⊆ A := mem_powerset.mp (mem_product.mp hsub).1
  have hY : Y ⊆ U := mem_powerset.mp (mem_product.mp hsub).2
  refine ⟨S, hS, Y, hY, hm, hq, ?_⟩
  intro ht j hj x hx
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hj
  obtain ⟨he,hu⟩ := mem_inter.mp hx
  by_contra hy
  have hnew : (insert j S, insert x Y) ∈ M := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_powerset.mpr (insert_subset ha hS),
      mem_powerset.mpr (insert_subset hu hY)⟩, hm.insert hn hy he,
      by simpa only [card_insert_of_notMem hn] using Nat.succ_le_of_lt ht⟩
  have hle : (insert j S).card ≤ S.card := hmax _ hnew
  rw [card_insert_of_notMem hn] at hle
  omega

/-- Full blocks have one-based numbers and endpoints bH. -/
def block (f : ℕ → ι) (H b : ℕ) := pref f (b*H) \ pref f (b*H-H)

def cuts (t H P : ℕ) := Ioc 0 ((t-2*P)/H)

theorem block_card {f : ℕ → ι} (inj : Set.InjOn f ↑(Ioc 0 t)) (hb : b*H ≤ t) :
    (block f H b).card ≤ H := by
  rw [block, card_sdiff_of_subset (pref_mono _ (Nat.sub_le _ _)),
    pref_card inj hb, pref_card inj ((Nat.sub_le _ _).trans hb)]
  omega

theorem cut_end (hH : 0 < H) (hb : b ∈ cuts t H P) : b*H + 2*P ≤ t := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hb
  have := (Nat.le_div_iff_mul_le hH).mp hu
  have : 0 < b*H := Nat.mul_pos hl hH
  omega

noncomputable def successes (ω : Sample n k) (B : Finset (Clause (Fin n))) (T : Finset (Fin n))
    (idx : ℕ → Index n k) (pos : ℕ → Fin n) (A : Finset (Index n k)) (t H P l : ℕ) :=
  (cuts t H P).filter fun b =>
    b*H < (outside B T).card ∧ ∃ S ⊆ A ∩ block idx H b, ∃ Y, S.card = 4*l ∧
      Disjoint Y (T ∪ pref pos (b*H)) ∧ Matches (fun j => (ω j).1.val \ T) S Y

variable {ω : Sample n k} {B : Finset (Clause (Fin n))} {T : Finset (Fin n)}
  {idx : ℕ → Index n k} {pos : ℕ → Fin n} {a e : Index n k → ℕ}
  {V pools : Index n k → Finset (Fin n)} {A : Finset (Index n k)} {j : Index n k}

/-- At batch boundaries, position and batch endpoint select the same rows. -/
theorem Description.mem_pref_iff (r : Description ω B T L t h idx pos a e V)
    (hh : 0 < h) {m : ℕ} (align : h ∣ m) (hm : m ≤ t) (hj : j ∈ pref idx t) :
    j ∈ pref idx m ↔ a j ≤ m := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  rw [r.endpoint _ hi]
  constructor
  · intro hmem
    obtain ⟨u, hu, he⟩ := mem_image.mp hmem
    obtain rfl := r.distinct (Ioc_subset_Ioc_right hm hu) hi he
    obtain ⟨w, rfl⟩ := align
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hu
    have hd : (u-1)/h < w := (Nat.div_lt_iff_lt_mul hh).mpr (by rw [mul_comm]; omega)
    exact (min_le_right _ _).trans (Nat.mul_le_mul_left h hd)
  · intro ha
    exact mem_image_of_mem idx (mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,
      (batch_bounds hh hi).1.trans ha⟩)

theorem Description.mem_block_iff (r : Description ω B T L t h idx pos a e V)
    (hh : 0 < h) (align : h ∣ H) (hb : b*H ≤ t) (hj : j ∈ pref idx t) :
    j ∈ block idx H b ↔ b*H-H < a j ∧ a j ≤ b*H := by
  have hd := align.trans (Nat.dvd_mul_left H b)
  rw [block, mem_sdiff, r.mem_pref_iff hh hd hb hj,
    r.mem_pref_iff hh (Nat.dvd_sub hd align) ((Nat.sub_le _ _).trans hb) hj]
  omega

private theorem Description.block_cover (r : Description ω B T L t h idx pos a e V)
    (hh : 0 < h) (hH : 0 < H) (align : h ∣ H) (hA : A ⊆ pref idx t)
    (old : ∀ j ∈ A, (ω j).1.val \ V j ⊆ pools j) (P l b : ℕ) :
    ∃ R Y, b ∈ cuts t H P →
      R ⊆ A ∧ R.card ≤ (if b ∈ successes ω B T idx pos A t H P l then H else 0) + 4*l ∧
      (Y.card ≤ 4*l ∧ Y ⊆ (A ∩ block idx H b).biUnion pools) ∧
      ∀ j ∈ A ∩ block idx H b, j ∉ R → (ω j).1.val \ V j ⊆ block pos H b ∪ Y := by
  by_cases hb : b ∈ cuts t H P
  · let D := A ∩ block idx H b
    let U := D.biUnion pools \ (T ∪ pref pos (b*H))
    have ht := (Nat.le_add_right _ _).trans (cut_end hH hb)
    have future (j) (hj : j ∈ D) (x) (hx : x ∈ (ω j).1.val \ V j)
        (hn : x ∉ block pos H b) :
        x ∈ ((ω j).1.val \ T) ∩ U ∧ x ∈ outside B T \ pref pos (b*H) := by
      obtain ⟨ha,hblock⟩ := mem_inter.mp hj
      have haj := (r.mem_block_iff hh align ht (hA ha)).mp hblock
      have hp := old j ha hx
      obtain ⟨hv, hnv⟩ := mem_sdiff.mp hx
      rw [r.pool j (hA ha)] at hnv
      obtain ⟨hnt, hnp⟩ := notMem_union.mp hnv
      have hne : x ∉ pref pos (b*H) :=
        fun h => hn (mem_sdiff.mpr ⟨h, fun h' => hnp (pref_mono pos haj.1.le h')⟩)
      have hvar := mem_sdiff.mpr ⟨hv,hnt⟩
      refine ⟨mem_inter.mpr ⟨hvar, mem_sdiff.mpr
        ⟨mem_biUnion.mpr ⟨j, hj, hp⟩, notMem_union.mpr ⟨hnt,hne⟩⟩⟩, mem_sdiff.mpr ⟨?_,hne⟩⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp (hA ha)
      exact mem_biUnion.mpr ⟨_, r.ordered.rows i, hvar⟩
    by_cases hreal : b*H < (outside B T).card
    · obtain ⟨S, hs, Y, hy, hm, hq, hcov⟩ :=
        capped_matching (fun j => (ω j).1.val \ T) D U (4*l)
      rcases hq.eq_or_lt with he | hlt
      · have hsuc : b ∈ successes ω B T idx pos A t H P l :=
          mem_filter.mpr ⟨hb, hreal, S, hs, Y, he, Disjoint.mono_left hy sdiff_disjoint, hm⟩
        refine ⟨D, ∅, fun _ => ⟨inter_subset_left, ?_, ⟨Nat.zero_le _, empty_subset _⟩,
          fun _ h hn => (hn h).elim⟩⟩
        rw [ite_eq_left hsuc]
        exact (card_le_card inter_subset_right).trans
          ((block_card r.distinct ht).trans (Nat.le_add_right _ _))
      · refine ⟨S, Y, fun _ => ⟨hs.trans inter_subset_left, hlt.le.trans (Nat.le_add_left _ _),
          ⟨hm.1.ge.trans hlt.le, hy.trans sdiff_subset⟩, ?_⟩⟩
        intro j hj hn x hx
        apply mem_union.mpr
        exact or_iff_not_imp_left.mpr fun h =>
          hcov hlt j (mem_sdiff.mpr ⟨hj,hn⟩) (future j hj x hx h).1
    · refine ⟨∅, ∅, fun _ => ⟨empty_subset _, Nat.zero_le _, ⟨Nat.zero_le _, empty_subset _⟩, ?_⟩⟩
      intro j hj _ x hx
      refine mem_union_left _ ?_
      by_contra hn
      obtain ⟨hu, hnu⟩ := mem_sdiff.mp (future j hj x hx hn).2
      exact hnu (r.ordered.exhausted ht (le_of_not_gt hreal) hu)
  · exact ⟨∅, ∅, fun h => (hb h).elim⟩

/-- Retire the successful blocks, row endpoints of incomplete switches, and the
    terminal segment. Variable endpoints come from the old active pools. The
    new block number is determined by the row's batch endpoint alone. -/
theorem Description.retire (r : Description ω B T L t h idx pos a e V)
    (hh : 0 < h) (hH : 0 < H) (align : h ∣ H) (hA : A ⊆ pref idx t)
    (old : ∀ j ∈ A, (ω j).1.val \ V j ⊆ pools j) (P l : ℕ) :
    ∃ R ⊆ A, R.card ≤ (successes ω B T idx pos A t H P l).card * H +
        (2*P+H) + (t/H)*(4*l) ∧
      ∃ Y : ℕ → Finset (Fin n),
        (∀ b ∈ cuts t H P, (Y b).card ≤ 4*l ∧ Y b ⊆ (A ∩ block idx H b).biUnion pools) ∧
        ∀ j ∈ A \ R,
          let b := (a j-1)/H+1
          b ∈ cuts t H P ∧ j ∈ block idx H b ∧
            (ω j).1.val \ V j ⊆ block pos H b ∪ Y b := by
  choose M Y hm using r.block_cover hh hH align hA old P l
  let q := (t-2*P)/H
  let tail := A \ pref idx (q*H)
  let R := tail ∪ (cuts t H P).biUnion M
  have ht : q*H ≤ t := (Nat.div_mul_le_self (t-2*P) H).trans (Nat.sub_le _ _)
  have htail : tail.card ≤ 2*P+H := by
    refine (card_le_card (sdiff_subset_sdiff hA (Subset.refl _))).trans ?_
    rw [card_sdiff_of_subset (pref_mono idx ht), pref_card r.distinct le_rfl,
      pref_card r.distinct ht]
    have := Nat.mod_lt (t-2*P) hH
    have he := Nat.div_add_mod (t-2*P) H
    rw [mul_comm H] at he
    unfold q
    omega
  refine ⟨R, union_subset sdiff_subset (biUnion_subset.mpr fun b hb => (hm b hb).1),
    ?_, Y, fun b hb => (hm b hb).2.2.1, ?_⟩
  · refine (card_union_le _ _).trans ((Nat.add_le_add htail
      (card_biUnion_le.trans (sum_le_sum (fun b hb => (hm b hb).2.1)))).trans ?_)
    have hs : successes ω B T idx pos A t H P l ⊆ cuts t H P := filter_subset _ _
    rw [sum_add_distrib, sum_ite_mem _ _ (fun _ => H), inter_eq_right.mpr hs,
      sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    have hq : (cuts t H P).card ≤ t/H := by
      rw [cuts, Nat.card_Ioc, Nat.sub_zero]
      exact Nat.div_le_div_right (Nat.sub_le _ _)
    have := Nat.mul_le_mul_right (4*l) hq
    omega
  · intro j hj b
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hj
    have hpre : j ∈ pref idx (q*H) := by
      by_contra h
      exact hn (mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩))
    have hup := (r.mem_pref_iff hh (align.trans (Nat.dvd_mul_left H q)) ht (hA ha)).mp hpre
    have hpos : 0 < a j := by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (hA ha)
      rw [r.endpoint _ hi]
      exact lt_of_lt_of_le (mem_Ioc.mp hi).1 (batch_bounds hh hi).1
    have hb : b ∈ cuts t H P := mem_Ioc.mpr ⟨Nat.succ_pos _,
      (Nat.div_lt_iff_lt_mul hH).mpr (show a j-1 < q*H by omega)⟩
    have hjb : j ∈ block idx H b := by
      apply (r.mem_block_iff hh align ((Nat.le_add_right _ _).trans (cut_end hH hb)) (hA ha)).mpr
      have := Nat.div_mul_le_self (a j-1) H
      have hu := Nat.lt_mul_div_succ (a j-1) hH
      rw [mul_comm] at hu
      unfold b
      rw [Nat.succ_mul] at hu ⊢
      omega
    exact ⟨hb, hjb, (hm b hb).2.2.2 j (mem_inter.mpr ⟨ha,hjb⟩)
      fun hmj => hn (mem_union_right _ (mem_biUnion.mpr ⟨b,hb,hmj⟩))⟩

omit [DecidableEq ι] in
/-- A block at a finer scale intersects at most two preceding blocks, even if
    its start and end are not boundaries at the preceding scale. -/
theorem two_pools {a : ι → ℕ} {pools : ι → Finset σ} {A D : Finset ι}
    {oldH oldl m : ℕ} (hpos : 0 < oldH) (hle : H ≤ oldH) (Q : ℕ → Finset σ)
    (hp : ∀ j ∈ A, pools j = Q ((a j-1)/oldH+1))
    (hq : ∀ b, (Q b).card ≤ oldH+4*oldl) (hd : D ⊆ A)
    (ha : ∀ j ∈ D, m-H < a j ∧ a j ≤ m) :
    (D.biUnion pools).card ≤ 2*(oldH+4*oldl) := by
  let q := (m-H)/oldH
  have hs : D.biUnion pools ⊆ Q (q+1) ∪ Q (q+2) := by
    apply biUnion_subset.mpr
    intro j hj
    rw [hp j (hd hj)]
    obtain ⟨hl, hu⟩ := ha j hj
    have hlo : q ≤ (a j-1)/oldH := Nat.div_le_div_right (by omega)
    have hhi : (a j-1)/oldH < q+2 := by
      have ht := Nat.lt_mul_div_succ (m-H) hpos
      rw [mul_comm] at ht
      apply (Nat.div_lt_iff_lt_mul hpos).mpr
      rw [Nat.succ_mul]
      unfold q
      omega
    rcases show (a j-1)/oldH = q ∨ (a j-1)/oldH = q+1 by omega with h | h
    · rw [h]; exact subset_union_left
    · rw [h]; exact subset_union_right
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add (hq _) (hq _)))

end ProofComplexity.Records
