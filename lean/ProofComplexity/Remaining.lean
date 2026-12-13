module
public import ProofComplexity.Restart

/-! The remaining-cut case, Round 13 §5. Work with the original draw indices
    at one successful cut. All tests here are deterministic. -/

@[expose] public section
namespace ProofComplexity.Records
open Finset Real
open scoped Classical

variable {n k L t h i G l : ℕ} {ω : Sample n k} {B : Finset (Clause (Fin n))}
  {T : Finset (Fin n)} {idx : ℕ → Index n k} {pos : ℕ → Fin n}
  {a e : Index n k → ℕ} {V : Index n k → Finset (Fin n)}
  {x : ℝ} {A D J : Finset (Index n k)}

def band (G w : ℕ) := Nat.log 2 (w/G)

theorem band_bounds {w : ℕ} (hg : 0 < G) (hw : G ≤ w) :
    2^band G w * G ≤ w ∧ w < 2*(2^band G w * G) := by
  have h1 : 1 ≤ w/G := (Nat.le_div_iff_mul_le hg).mpr (by simpa)
  refine ⟨(Nat.le_div_iff_mul_le hg).mp (Nat.pow_log_le_self 2 (by omega)), ?_⟩
  have hx := (Nat.div_lt_iff_lt_mul hg).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (w/G))
  rw [pow_succ', mul_assoc] at hx
  exact hx

/-- Every unused main draw with endpoint within w of the cut has its
    position in the next w slots. This includes the short final batch. -/
theorem Description.endpoint_window (r : Description ω B T L t h idx pos a e V)
    (hh : 0 < h) (w : ℕ) (hs : J ⊆ pref idx t \ pref idx i)
    (hw : ∀ j ∈ J, a j - i ≤ w) : J.card ≤ w := by
  have sub : J ⊆ (Ioc i (i+w)).image idx := by
    intro j hj
    obtain ⟨h, hn⟩ := mem_sdiff.mp (hs hj)
    have bound := hw _ hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    have hlt : i < p := lt_of_not_ge fun h =>
      hn (mem_image_of_mem idx (mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1,h⟩))
    rw [r.endpoint _ hp] at bound
    have := (batch_bounds hh hp).1
    exact mem_image_of_mem _ (mem_Ioc.mpr ⟨hlt, by omega⟩)
  simpa only [Nat.card_Ioc, Nat.add_sub_cancel_left] using (card_le_card sub).trans card_image_le

private theorem decay {y : ℝ} {w : ℕ} (hy : 0 < y) (h : 16 * log y ≤ w) :
    (7/8:ℝ)^w ≤ (y^2)⁻¹ := by
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_inv, log_pow]
  push_cast
  have hx := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7/8)
  linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) w)]

private theorem growth {y : ℝ} {w q : ℕ} (hy : 0 < y) (h : 7 * (q:ℝ) * log y ≤ w) :
    y^q ≤ (7/6:ℝ)^w := by
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
  have hx := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (7/6:ℝ)⁻¹)
  rw [log_inv] at hx
  linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) w)]

/-- Bin j has at most 2·2^j G rows and every term is at most 4^(-j). -/
private theorem Description.distant_tail (r : Description ω B T L t h idx pos a e V)
    (hh : 0 < h) (hg : h ≤ G) (w : Index n k → ℕ)
    (hs : J ⊆ pref idx t \ pref idx i) (hd : ∀ j ∈ J, G ≤ a j - i)
    (hx : ∀ j ∈ J, 200 * log (((2^band G (a j-i)*G : ℕ):ℝ) / h) ≤ w j) :
    (∑ j ∈ J, (7/8:ℝ)^(w j)) ≤ 4*G := by
  let d (j : Index n k) := band G (a j-i)
  have hG := hh.trans_le hg
  have hidx (j) (hj : j ∈ J) : d j ∈ range (t+1) := by
    refine mem_range.mpr (Nat.lt_add_one_of_le ((Nat.log_le_self _ _).trans ?_))
    exact (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans
      (r.endpoint_bounds hh (mem_sdiff.mp (hs hj)).1).1)
  rw [← sum_fiberwise_of_maps_to hidx]
  calc
    _ ≤ ∑ b ∈ range (t+1), 2 * (G:ℝ) * (1/2:ℝ)^b := by
      refine sum_le_sum fun b _ => ?_
      let K := J.filter fun j => d j = b
      have hc : K.card ≤ 2*(2^b*G) := by
        refine r.endpoint_window hh _ ((filter_subset _ _).trans hs) ?_
        intro j hj
        obtain ⟨hj, he⟩ := mem_filter.mp hj
        rw [← he]
        exact (band_bounds hG (hd j hj)).2.le
      have bound (j) (hj : j ∈ K) : (7/8:ℝ)^(w j) ≤ (((2:ℝ)^b)^2)⁻¹ := by
        obtain ⟨hj, he⟩ := mem_filter.mp hj
        have hu := hx _ hj
        change 200 * log (((2^d j*G : ℕ):ℝ) / h) ≤ w j at hu
        rw [he] at hu
        push_cast at hu
        have hb : (2:ℝ)^b ≤ 2^b*G/h := (le_div_iff₀ (by positivity : (0:ℝ) < h)).mpr
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hg) (by positivity))
        refine decay (by positivity) ?_
        linarith [log_le_log (by positivity) hb, log_nonneg (one_le_pow₀
          (by norm_num : (1:ℝ) ≤ 2) (n := b))]
      refine (sum_le_card_nsmul _ _ _ bound).trans ?_
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc)
        (by positivity : 0 ≤ (((2:ℝ)^b)^2)⁻¹)).trans_eq ?_
      push_cast
      rw [div_pow, one_pow]
      field_simp
    _ ≤ 4*G := by
      rw [← mul_sum]
      have he := geom_sum_mul_neg ((1:ℝ)/2) (t+1)
      have hs' : (∑ b ∈ range (t+1), (1/2:ℝ)^b) ≤ 2 := by
        linarith [show 0 ≤ (1/2:ℝ)^(t+1) by positivity]
      linarith [mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) G)]

/-- J consists of the indices unused at restart and M is the entire main list. -/
noncomputable def accessibleFresh (J M : Finset (Index n k)) (w : Index n k → ℕ) :=
  (J \ M).filter fun j => (w j : ℝ) ≤ 20 * log k

noncomputable def accessibleDistant (J M : Finset (Index n k)) (a w : Index n k → ℕ)
    (i G h : ℕ) :=
  (J ∩ M).filter fun j => G ≤ a j - i ∧
    (w j : ℝ) ≤ 200 * log (((2^band G (a j-i)*G : ℕ):ℝ) / h)

/-- The near rows and the two accessible sets each cost at most G. The
    inaccessible fresh and distant classes together cost at most 5G. -/
theorem Description.remaining_potential (r : Description ω B T L t h idx pos a e V)
    (w : Index n k → ℕ) (hh : 0 < h) (hg : h ≤ G) (hk : 1 ≤ k)
    (hs : J ⊆ A \ pref idx i) (hA : A.card ≤ G*k^2)
    (hf : (accessibleFresh J (pref idx t) w).card ≤ G)
    (hd : (accessibleDistant J (pref idx t) a w i G h).card ≤ G) :
    (∑ j ∈ J, (7/8:ℝ)^(w j)) ≤ 8*G := by
  let M := pref idx t
  let F := accessibleFresh J M w
  let Q := accessibleDistant J M a w i G h
  let N := (J ∩ M).filter fun j => a j - i < G
  let f (j : Index n k) := (7/8:ℝ)^(w j)
  have hmain : J ∩ M ⊆ M \ pref idx i :=
    fun j hj => mem_sdiff.mpr ⟨(mem_inter.mp hj).2, (mem_sdiff.mp (hs (mem_inter.mp hj).1)).2⟩
  have hn : N.card ≤ G := r.endpoint_window hh _ ((filter_subset _ _).trans hmain)
    (fun _ hj => (mem_filter.mp hj).2.le)
  have hsml (S : Finset (Index n k)) (h : S.card ≤ G) : ∑ j ∈ S, f j ≤ G := by
    refine le_trans (sum_le_card_nsmul S f 1 (fun _ _ => pow_le_one₀
      (by norm_num) (by norm_num))) ?_
    simpa using (show (S.card : ℝ) ≤ G by exact_mod_cast h)
  have h1 : ∑ j ∈ J \ M, f j ≤ 2*G := by
    have hf' : F ⊆ J \ M := filter_subset _ _
    rw [← sum_sdiff hf']
    have h2 : (∑ j ∈ (J \ M) \ F, f j) ≤ G := by
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      have hpos : (0:ℝ) < k := by positivity
      have hc : ((J \ M) \ F).card ≤ G*k^2 := (card_le_card (sdiff_subset.trans
        (sdiff_subset.trans (hs.trans sdiff_subset)))).trans hA
      refine (sum_le_card_nsmul _ f ((k:ℝ)^2)⁻¹ ?_).trans ?_
      · intro j hj
        obtain ⟨hj, hno⟩ := mem_sdiff.mp hj
        have hx : ¬ (w j:ℝ) ≤ 20 * log k := fun h => hno (mem_filter.mpr ⟨hj,h⟩)
        exact decay hpos (by linarith [log_nonneg hk'])
      · rw [nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        exact_mod_cast hc
    linarith [hsml F hf]
  have h2 : ∑ j ∈ J ∩ M, f j ≤ 6*G := by
    have hq : Q ⊆ J ∩ M := filter_subset _ _
    have hn' : N ⊆ (J ∩ M) \ Q := by
      intro j hj
      obtain ⟨hmem, hlt⟩ := mem_filter.mp hj
      exact mem_sdiff.mpr ⟨hmem, fun h => hlt.not_ge (mem_filter.mp h).2.1⟩
    rw [← sum_sdiff hq, ← sum_sdiff hn']
    let R := ((J ∩ M) \ Q) \ N
    have hmem : R ⊆ J ∩ M := sdiff_subset.trans sdiff_subset
    have hfar (j) (hj : j ∈ R) : G ≤ a j - i :=
      le_of_not_gt fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hmem hj, h⟩)
    have htail : (∑ j ∈ R, f j) ≤ 4*G := by
      apply r.distant_tail hh hg w (hmem.trans hmain) hfar
      intro j hj
      exact le_of_not_ge fun h => (mem_sdiff.mp (mem_sdiff.mp hj).1).2
        (mem_filter.mpr ⟨hmem hj, hfar j hj, h⟩)
    linarith [hsml Q hd, hsml N hn]
  change (∑ j ∈ J, f j) ≤ 8*G
  rw [← sum_inter_add_sum_sdiff J M]
  linarith

private theorem few_expensive (w : Index n k → ℕ) {R : Finset (Index n k)}
    (hs : R ⊆ D) {y : ℝ} {q : ℕ} (hy : 1000 ≤ y)
    (hw : ∀ j ∈ R, y^(q+2) ≤ (7/6:ℝ)^(w j))
    (hb : (∑ j ∈ D, (7/6:ℝ)^(w j)) ≤ 2000*l*y^q) : 20 * R.card ≤ l := by
  have hy' : 0 < y := by linarith
  have h1 := (sum_le_sum hw).trans ((sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => by positivity)).trans hb)
  rw [sum_const, nsmul_eq_mul, pow_add, mul_comm (y^q), ← mul_assoc] at h1
  have h2 := le_of_mul_le_mul_right h1 (by positivity : 0 < y^q)
  have h3 : 40000 ≤ y^2 := by nlinarith
  exact_mod_cast (show (20:ℝ)*R.card ≤ l by
    linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) R.card)])

/-- A global cap, so dropping the heavy rows at a distant cut still
    leaves at least one fifth of l marks. -/
theorem Description.few_heavy (r : Description ω B T L t h idx pos a e V)
    (hx : 1000 ≤ x) (hp : x ≤ log k) (hl : 2*L ≤ G*k^2)
    (hg : (G:ℝ) ≤ 3*l*x^4) :
    20 * ((pref idx t).filter fun j => k < 2*e j).card ≤ l := by
  have hx' : 0 < x := by linarith
  have hkk := hp.trans (log_le_self (Nat.cast_nonneg (α := ℝ) k))
  have hk : (1000:ℝ) ≤ k := hx.trans hkk
  have hpos : (0:ℝ) < k := by linarith
  have h1 := log_le_sub_one_of_pos (show 0 < (k:ℝ)/256 by positivity)
  rw [log_div (by positivity) (by norm_num)] at h1
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 256)
  have hm : 128*log k ≤ k := by linarith
  refine few_expensive (q := 6) e (filter_subset _ _) hk ?_ (r.exponential.trans ?_)
  · intro j hj
    have ht : (k:ℝ) < 2 * e j := by exact_mod_cast (mem_filter.mp hj).2
    apply growth hpos
    norm_num
    linarith
  · have hl' : (2:ℝ)*L ≤ G*(k:ℝ)^2 := by exact_mod_cast hl
    have h3 : (G:ℝ) ≤ 3*l*(k:ℝ)^4 := hg.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx'.le hkk _) (by positivity))
    linarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (k:ℝ)),
      show 0 ≤ (l:ℝ)*(k:ℝ)^6 by positivity]

private theorem few_wide (w : Index n k → ℕ) (hx : 1000 ≤ x)
    (hl : l ≤ G) (hg : (G:ℝ) ≤ 3*l*x^4)
    (hc : (∑ j ∈ D, (7/6:ℝ)^(w j)) ≤ 70*(8*G) + 49/36*l) :
    20 * (D.filter fun j => 70 * log x < w j).card ≤ l := by
  have hx' : 0 < x := by linarith
  refine few_expensive (q := 4) w (filter_subset _ _) hx ?_ (hc.trans ?_)
  · intro j hj
    have h := (mem_filter.mp hj).2
    apply growth hx'
    norm_num
    linarith [log_nonneg (by linarith : 1 ≤ x)]
  · have hl' : (l:ℝ) ≤ G := by exact_mod_cast hl
    linarith [show 0 ≤ (l:ℝ)*x^4 by positivity]

/-- Apply to w j = |support(j) \ U| and the l new draws from Description.restart.
    Pointwise truncation of the exponential sum also bounds total hits by
    70 l log x, without relying on independence across multiple cuts. -/
theorem Description.remaining (r : Description ω B T L t h idx pos a e V)
    (w : Index n k → ℕ) (hh : 0 < h) (hl : h ≤ l) (hlg : l ≤ G)
    (hx : 1000 ≤ x) (hp : x ≤ log k) (hL : 2*L ≤ G*k^2)
    (hlo : (h:ℝ)*x^10 ≤ G) (hhi : (G:ℝ) ≤ 3*l*x^4)
    (hA : A.card ≤ 2*L) (hD : D ⊆ A \ pref idx i) (hd : D.card = l)
    (hc : (∑ j ∈ D, (7/6:ℝ)^(w j)) ≤
      70 * (∑ j ∈ A \ pref idx i, (7/8:ℝ)^(w j)) + 49/36*l)
    (hf : (accessibleFresh (A \ pref idx i) (pref idx t) w).card < (l+3)/4)
    (hq : (accessibleDistant (A \ pref idx i) (pref idx t) a w i G h).card < (l+3)/4) :
    ∃ S ⊆ A \ pref idx i, S.card = (l+2)/3 ∧
      ∀ j ∈ S, j ∈ pref idx t ∧ i < a j ∧ a j - i < G ∧ 2*e j ≤ k ∧
        (w j:ℝ) ≤ 70 * log x := by
  let M := pref idx t
  let J := A \ pref idx i
  let F := accessibleFresh J M w
  let Q := accessibleDistant J M a w i G h
  let E := M.filter fun j => k < 2*e j
  let R := D.filter fun j => 70 * log x < w j
  have hx' : 0 < x := by linarith
  have hlog : 0 ≤ log x := log_nonneg (by linarith)
  have hk : (1:ℝ) ≤ k := by linarith [log_le_self (Nat.cast_nonneg (α := ℝ) k)]
  have hpot := r.remaining_potential (J := A \ pref idx i) (i := i) w hh (hl.trans hlg)
    (by exact_mod_cast hk) (Subset.refl _) (hA.trans hL) (by omega) (by omega)
  have hR : 20 * R.card ≤ l := few_wide w hx hlg hhi (hc.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hpot (by norm_num : (0:ℝ) ≤ 70)) _))
  have hE : 20 * E.card ≤ l := r.few_heavy hx hp hL hhi
  have hcount : (l+2)/3 ≤ (D \ (F ∪ Q ∪ E ∪ R)).card := by
    change F.card < _ at hf
    change Q.card < _ at hq
    have hc : D.card ≤ (D \ (F ∪ Q ∪ E ∪ R)).card + (F ∪ Q ∪ E ∪ R).card :=
      card_le_card_sdiff_add_card
    have := card_union_le F Q
    have := card_union_le (F ∪ Q) E
    have := card_union_le (F ∪ Q ∪ E) R
    omega
  obtain ⟨S, hs, he⟩ := exists_subset_card_eq hcount
  refine ⟨S, hs.trans (sdiff_subset.trans hD), he, ?_⟩
  intro j hj
  obtain ⟨hj, hn⟩ := mem_sdiff.mp (hs hj)
  simp only [mem_union, not_or] at hn
  obtain ⟨⟨⟨hnf, hnq⟩, hne⟩, hnr⟩ := hn
  have hw : (w j:ℝ) ≤ 70 * log x :=
    le_of_not_gt fun ht => hnr (mem_filter.mpr ⟨hj,ht⟩)
  have hm : j ∈ M := by
    by_contra h
    refine hnf (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hD hj,h⟩, hw.trans ?_⟩)
    have h1 := log_le_sub_one_of_pos (show 0 < x/8 by positivity)
    rw [log_div (by positivity) (by norm_num)] at h1
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
  refine ⟨hm, ?_, ?_, le_of_not_gt fun ht => hne (mem_filter.mpr ⟨hm,ht⟩), hw⟩
  · have hnpre := (mem_sdiff.mp (hD hj)).2
    obtain ⟨p, hpos, rfl⟩ := mem_image.mp hm
    have hlt : i < p := lt_of_not_ge fun h =>
      hnpre (mem_image_of_mem idx (mem_Ioc.mpr ⟨(mem_Ioc.mp hpos).1,h⟩))
    rw [r.endpoint p hpos]
    exact hlt.trans_le (batch_bounds hh hpos).1
  · by_contra! hfar
    refine hnq (mem_filter.mpr ⟨mem_inter.mpr ⟨hD hj,hm⟩, hfar, hw.trans ?_⟩)
    let b := band G (a j-i)
    have hbg : G ≤ 2^b*G := Nat.le_mul_of_pos_left _ (by positivity)
    have hu : x^10 ≤ (((2^b*G : ℕ):ℝ) / h) := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < h), mul_comm]
      exact hlo.trans (by exact_mod_cast hbg)
    have he := log_le_log (by positivity) hu
    rw [log_pow] at he
    change 70 * log x ≤ 200 * log (((2^b*G : ℕ):ℝ) / h)
    norm_num at he ⊢
    linarith only [hlog,he]

end ProofComplexity.Records
