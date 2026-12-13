module
public import ProofComplexity.Transition
public import ProofComplexity.Cut
public import ProofComplexity.RetirePrice

/-! Uniform count of near marks in a fixed main description, Round 13 §5. -/

@[expose] public section
namespace ProofComplexity.Records.Entry
open Finset Real
open scoped Classical

variable {n k t h L H P l G b d : ℕ} {x W A : ℝ} {u : Entry n k}

def nearRows (u : Entry n k) (t H G b : ℕ) :=
  (rowsAt u.T.card u.V t).filter fun j =>
    b*H < u.endpoint j ∧ u.endpoint j - b*H < G ∧ 2*u.e j ≤ k

def nearVars (u : Entry n k) (H b : ℕ) :=
  varsAt u.T u.V (b*H) \ varsAt u.T u.V (b*H-H)

noncomputable def nearBad (u : Entry n k) (t H P l G : ℕ) (W x : ℝ) :=
  (rowSamples u.V u.pool u.e).filter fun ω =>
    ∃ J ⊆ cuts t H P, W ≤ J.card * (l:ℝ) * x^4 ∧
      ∀ b ∈ J, ∃ S ⊆ u.nearRows t H G b, S.card = (l+2)/3 ∧
        ∃ O ⊆ u.nearVars H b, O.card = 3*l ∧
          ∀ j ∈ S, (((ω j).1.val ∩ O).card : ℝ) ≤ 70*log x

variable {ω : Sample n k} {B : Finset (Clause (Fin n))} {idx : ℕ → Index n k}
  {pos : ℕ → Fin n} {a : Index n k → ℕ}

private theorem near_vars_eq (r : Description ω B u.T L t h idx pos a u.e u.V)
    (hh : 0 < h) (hn : u.T.card+t < n) (hH : 0 < H) (align : h ∣ H)
    (hb : b ∈ cuts t H P) :
    u.nearVars H b = (Ioc (b*H-H) (b*H)).image pos := by
  have ht := (Nat.le_add_right _ _).trans (cut_end hH hb)
  have hd := align.trans (Nat.dvd_mul_left H b)
  rw [nearVars, r.recover_vars hh hn ht (.inr hd),
    r.recover_vars hh hn ((Nat.sub_le _ _).trans ht) (.inr (Nat.dvd_sub hd align))]
  ext x
  constructor
  · intro hx
    obtain ⟨hv,hout⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    refine mem_image_of_mem _ (mem_Ioc.mpr ⟨?_, (mem_Ioc.mp hi).2⟩)
    exact lt_of_not_ge fun h => hout (mem_image_of_mem _ (mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,h⟩))
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    have hi' : i ∈ Ioc 0 (b*H) := mem_Ioc.mpr ⟨by omega,hu⟩
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ hi', ?_⟩
    intro hmem
    obtain ⟨j,hj,he⟩ := mem_image.mp hmem
    have hj' := Ioc_subset_Ioc_right ((Nat.sub_le _ _).trans ht) hj
    have := r.ordered.injective hj' (Ioc_subset_Ioc_right ht hi') he
    have := (mem_Ioc.mp hj).2
    omega

/-- A restart with enough omissions and small residual widths supplies the
    marks, using only data recoverable from the main description. -/
theorem near_mark (r : Description ω B u.T L t h idx pos a u.e u.V)
    (hh : 0 < h) (hn : u.T.card+t < n) (hH : 0 < H) (align : h ∣ H)
    (hb : b ∈ cuts t H P) {S : Finset (Index n k)} {U : Finset (Fin n)}
    (hs : ∀ j ∈ S, j ∈ pref idx t ∧ b*H < a j ∧ a j - b*H < G ∧ 2*u.e j ≤ k ∧
      (((ω j).1.val \ U).card : ℝ) ≤ 70*log x)
    (hsize : S.card = (l+2)/3) (hO : 3*l ≤ ((Ioc (b*H-H) (b*H)).image pos \ U).card) :
    ∃ S ⊆ u.nearRows t H G b, S.card = (l+2)/3 ∧
      ∃ O ⊆ u.nearVars H b, O.card = 3*l ∧
        ∀ j ∈ S, (((ω j).1.val ∩ O).card : ℝ) ≤ 70*log x := by
  obtain ⟨O,ho,hcard⟩ := exists_subset_card_eq hO
  refine ⟨S, ?_, hsize, O, ?_, hcard, ?_⟩
  · intro j hj
    obtain ⟨h1,h2,h3,h4,_⟩ := hs j hj
    rw [nearRows, r.recover_rows hh hn le_rfl (.inl rfl), mem_filter,
      endpoint, r.recover_endpoint hh h1]
    exact ⟨h1,h2,h3,h4⟩
  · rw [near_vars_eq r hh hn hH align hb]
    exact ho.trans sdiff_subset
  · intro j hj
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hs j hj).2.2.2.2
    intro y hy
    obtain ⟨hv,hy⟩ := mem_inter.mp hy
    exact mem_sdiff.mpr ⟨hv,(mem_sdiff.mp (ho hy)).2⟩

private theorem near_rows_card (r : Description ω B u.T L t h idx pos a u.e u.V)
    (hh : 0 < h) (hn : u.T.card+t < n) (hH : 0 < H) (align : h ∣ H)
    (hb : b ∈ cuts t H P) : (u.nearRows t H G b).card ≤ G := by
  have ht := (Nat.le_add_right _ _).trans (cut_end hH hb)
  have hd := align.trans (Nat.dvd_mul_left H b)
  have hs : u.nearRows t H G b ⊆ (Ioc (b*H) (b*H+G)).image idx := by
    intro j hj
    rw [nearRows, r.recover_rows hh hn le_rfl (.inl rfl), mem_filter] at hj
    obtain ⟨h1,h2,h3,_⟩ := hj
    rw [endpoint, r.recover_endpoint hh h1] at h2 h3
    have hout := mt (r.mem_pref_iff hh hd ht h1).mp (not_le.mpr h2)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h1
    have hlo : b*H < i := lt_of_not_ge fun hu =>
      hout (mem_image_of_mem _ (mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,hu⟩))
    have hi' := (batch_bounds hh hi).1.trans_eq (r.endpoint i hi).symm
    exact mem_image_of_mem _ (mem_Ioc.mpr ⟨hlo,by omega⟩)
  exact (card_le_card hs).trans (card_image_le.trans (by rw [Nat.card_Ioc]; omega))

variable {J : Finset ℕ}

private def marks (J : Finset ℕ) (S : ℕ → Finset (Index n k)) :=
  J.biUnion fun b => (S b).image (Prod.mk b)

private theorem mem_marks {S : ℕ → Finset (Index n k)} {m : ℕ × Index n k} :
    m ∈ marks J S ↔ m.1 ∈ J ∧ m.2 ∈ S m.1 := by
  obtain ⟨b,j⟩ := m
  simp [marks]

private theorem card_marks {S : ℕ → Finset (Index n k)}
    (hs : ∀ b ∈ J, (S b).card = (l+2)/3) :
    (marks J S).card = J.card * ((l+2)/3) := by
  rw [marks, card_biUnion]
  · refine (sum_congr rfl (g := fun _ => (l+2)/3) fun b hb => ?_).trans (by simp)
    rw [card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he), hs b hb]
  · intro b _ c _ hne
    apply disjoint_left.mpr
    intro m hm hn
    obtain ⟨j,_,rfl⟩ := mem_image.mp hm
    obtain ⟨i,_,he⟩ := mem_image.mp hn
    exact hne (congrArg Prod.fst he.symm)

private def low (J : Finset ℕ) (x : ℝ) (S : ℕ → Finset (Index n k))
    (O : ℕ → Finset (Fin n)) (w : Sample n k) :=
  ∀ b ∈ J, ∀ j ∈ S b, (((w j).1.val ∩ O b).card : ℝ) ≤ 70*log x

/-- For one set of marks the test of a row is the union of omissions from
    distinct blocks. Use the complement as the formal outside-count set. -/
private theorem fixed_marks (r : Description ω B u.T L t h idx pos a u.e u.V)
    (hd : 0 < u.T.card) (hn : 2*(u.T.card+t) ≤ n) (hh : 0 < h)
    (hH : 0 < H) (align : h ∣ H) (hk : n ≤ k*h) (hl : h*x^6 ≤ (l:ℝ)) (hx : 1 ≤ x)
    (hj : J ⊆ cuts t H P) (S : ℕ → Finset (Index n k)) (O : ℕ → Finset (Fin n))
    (hs : ∀ b ∈ J, S b ⊆ u.nearRows t H G b ∧ (S b).card = (l+2)/3)
    (ho : ∀ b ∈ J, O b ⊆ u.nearVars H b ∧ (O b).card = 3*l) :
    (((rowSamples u.V u.pool u.e).filter (low J x S O)).card : ℝ) ≤
      (rowSamples u.V u.pool u.e).card * exp
        (J.card * (l:ℝ) * (70*log x - (1-exp (-1))*x^6)) := by
  let M := marks J S
  let U := fun b => univ \ O b
  have hnt : u.T.card + t < n := by omega
  have hp (m) (hm : m ∈ M) :
      m.2 ∈ pref idx t ∧ m.1*H < a m.2 ∧ 2*u.e m.2 ≤ k := by
    obtain ⟨hb,hj⟩ := mem_marks.mp hm
    have h := (hs _ hb).1 hj
    rw [nearRows, r.recover_rows hh hnt le_rfl (.inl rfl), mem_filter] at h
    obtain ⟨h1,h2,_,h3⟩ := h
    rw [endpoint, r.recover_endpoint hh h1] at h2
    exact ⟨h1,h2,h3⟩
  have hvalid : Cut.Valid M u.V U (fun m => O m.1) := by
    refine Cut.near (H := H) (a := a) O (fun m hm => ?_) r.ordered.injective ?_
    · have hb := r.endpoint_bounds hh (hp m hm).1
      exact ⟨(hp m hm).2.1, hb.1, hb.2.1⟩
    · intro m hm
      have hb := (mem_marks.mp hm).1
      have h := (ho _ hb).1
      rw [near_vars_eq r hh hnt hH align (hj hb)] at h
      rw [Nat.sub_mul, one_mul]
      exact fun y hy => mem_sdiff.mpr ⟨h hy, fun hu => (mem_sdiff.mp hu).2 hy⟩
  have hv (j) : 0 < (u.V j).card := by
    by_cases hj : j ∈ pref idx t
    · rw [(r.endpoint_bounds hh hj).2.2]; omega
    · rw [r.unused _ hj, card_univ, Fintype.card_fin]; omega
  have light (m) (hm : m ∈ M) : 2*u.e m.2 ≤ k ∧ 2*(u.V m.2).card ≤ n := by
    have hb := r.endpoint_bounds hh (hp m hm).1
    rw [hb.2.2]
    exact ⟨(hp m hm).2.2, by have := hb.1; omega⟩
  have hM : M.card = J.card * ((l+2)/3) := card_marks fun b hb => (hs b hb).2
  have hmean : J.card * (l:ℝ) * x^6 ≤
      ((k:ℝ)/n) * ∑ m ∈ M, ((O m.1).card : ℝ) := by
    have hm : J.card*l ≤ 3*M.card := by
      rw [hM, mul_left_comm 3]
      exact Nat.mul_le_mul_left _ (by omega)
    refine le_trans ?_ (Cut.near_mean (T := fun m => O m.1) hm
      (fun m hm => (ho _ (mem_marks.mp hm).1).2.ge))
    have hnl : (n:ℝ)*x^6 ≤ k*l := by
      have hk' : (n:ℝ) ≤ k*h := by exact_mod_cast hk
      nlinarith only [mul_le_mul_of_nonneg_right hk' (show (0:ℝ) ≤ x^6 by positivity),
        mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ k by positivity)]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ hn']
    linarith only [mul_le_mul_of_nonneg_left hnl
      (show (0:ℝ) ≤ J.card * (l:ℝ) by positivity)]
  refine le_trans ?_ ((hvalid.conditional u.pool r.count_le (by omega) hv light
    (J.card * (l:ℝ) * (70*log x)) _ hmean).trans_eq (by congr 2; ring))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  obtain ⟨hrow, hhits⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨hrow, (sum_le_card_nsmul _ _ (70*log x) ?_).trans ?_⟩
  · intro m hm
    obtain ⟨hb,hs⟩ := mem_marks.mp hm
    have eq : (w m.2).1.val \ U m.1 = (w m.2).1.val ∩ O m.1 := by ext; simp [U]
    rw [eq]
    exact hhits _ hb _ hs
  · rw [nsmul_eq_mul, hM, Nat.cast_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (mul_nonneg (by norm_num) (log_nonneg hx))
    exact_mod_cast (show (l+2)/3 ≤ l by omega)

private abbrev Pick (n k : ℕ) (J : Finset ℕ) :=
  ↥J → Finset (Index n k) × Finset (Fin n)

private noncomputable def picks (u : Entry n k) (t H l G : ℕ) (J : Finset ℕ) :
    Finset (Pick n k J) :=
  Fintype.piFinset fun b : ↥J =>
    (u.nearRows t H G b.val).powersetCard ((l+2)/3) ×ˢ
      (u.nearVars H b.val).powersetCard (3*l)

private def extend (f : Pick n k J) (b : ℕ) :=
  if hb : b ∈ J then f ⟨b,hb⟩ else (∅,∅)

private theorem picks_card (r : Description ω B u.T L t h idx pos a u.e u.V)
    (hh : 0 < h) (hn : u.T.card+t < n) (hH : 0 < H) (align : h ∣ H)
    (hj : J ⊆ cuts t H P) (hx : 3 ≤ x) (hHG : H ≤ G) (hG : (G:ℝ) ≤ 3*l*x^4) :
    ((picks u t H l G J).card : ℝ) ≤ exp (J.card * (l:ℝ) * (2+40*log x)) := by
  have hx' : (1:ℝ) ≤ x^5 := one_le_pow₀ (by linarith : 1 ≤ x)
  have hg : (G:ℝ) ≤ x^5*l := by
    refine hG.trans ?_
    have hx0 : 0 ≤ x := by linarith
    linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ (l:ℝ)*x^4 by positivity)]
  have cost {ι : Type} {F : Finset ι} (hF : F.card ≤ G) {s : ℕ} (hs : s ≤ 4*l) :
      ((F.powersetCard s).card : ℝ) ≤ exp (l * (1+4*log (x^5))) :=
    cover_price hx' ((Nat.cast_le.mpr hF).trans hg)
      (fun _ hj => mem_powerset.mpr (mem_powersetCard.mp hj).1)
      (fun _ hj => (mem_powersetCard.mp hj).2.trans_le hs)
  rw [picks, Fintype.card_piFinset, Nat.cast_prod]
  let C := exp (l * (1+4*log (x^5)))
  trans ∏ _b : ↥J, C*C
  · refine prod_le_prod₀ (fun _ _ => by positivity) ?_
    intro b _
    have hO : (u.nearVars H b.val).card ≤ G := by
      rw [near_vars_eq r hh hn hH align (hj b.property)]
      exact card_image_le.trans (by rw [Nat.card_Ioc]; omega)
    rw [card_product, Nat.cast_mul]
    exact mul_le_mul (cost (near_rows_card r hh hn hH align (hj b.property)) (by omega))
      (cost hO (by omega)) (by positivity) (exp_pos _).le
  · unfold C
    rw [prod_const, card_univ, Fintype.card_coe, ← exp_add, ← exp_nat_mul, log_pow]
    push_cast
    exact le_of_eq (by congr 1; ring)

private theorem saving (hw : 0 < W) (ha : 0 < A) (hx : 1000*(A+1000) ≤ x)
    {m : ℝ} (hm : W ≤ m*x^4) (hm0 : 0 ≤ m) :
    m*(2+40*log x) + m*(70*log x - (1-exp (-1))*x^6) ≤ -A*W*x-2*W := by
  have hx0 : 1 ≤ x := by linarith
  have hlog := log_le_sub_one_of_pos (show 0 < x by linarith)
  have he : exp (-1) ≤ 1/2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp 1]
  have hprice : 2+110*log x ≤ x^6/4 := by
    have h2 : x^2 ≤ x^6 := pow_le_pow_right₀ hx0 (by decide)
    nlinarith [mul_le_mul_of_nonneg_right (show 1000 ≤ x by linarith)
      (show 0 ≤ x by linarith)]
  have hcharge : A*x+2 ≤ x^2/4 := by nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ x)]
  have hprob : (1-exp (-1))*x^6 ≥ x^6/2 :=
    by linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ x^6 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hprice hm0, mul_le_mul_of_nonneg_left hprob hm0,
    mul_le_mul_of_nonneg_right hm (show 0 ≤ x^2 by positivity),
    mul_le_mul_of_nonneg_left hcharge hw.le]

private noncomputable def fixedCuts (u : Entry n k) (t H l G : ℕ) (J : Finset ℕ) (x : ℝ) :=
  (picks u t H l G J).biUnion fun f =>
    (rowSamples u.V u.pool u.e).filter (low J x (fun b => (extend f b).1) (fun b => (extend f b).2))

private theorem union_bound {ι : Type} {I : Finset ι} {F : ι → Finset (Sample n k)}
    {B : ℝ} (hf : ∀ i ∈ I, ((F i).card : ℝ) ≤ B) :
    ((I.biUnion F).card : ℝ) ≤ I.card * B := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ B hf

private theorem fixed_cuts (r : Description ω B u.T L t h idx pos a u.e u.V)
    (hd : 0 < u.T.card) (hn : 2*(u.T.card+t) ≤ n) (hh : 0 < h) (align : h ∣ H)
    (hw : 0 < W) (ha : 0 < A) (hx : 1000*(A+1000) ≤ x)
    (hH : 0 < H) (hk : n ≤ k*h) (hl : h*x^6 ≤ (l:ℝ)) (hHG : H ≤ G) (hG : (G:ℝ) ≤ 3*l*x^4)
    (hj : J ⊆ cuts t H P) (hm : W ≤ J.card * (l:ℝ) * x^4) :
    ((fixedCuts u t H l G J x).card : ℝ) ≤
      (rowSamples u.V u.pool u.e).card * exp (-A*W*x-2*W) := by
  unfold fixedCuts
  let R := (rowSamples u.V u.pool u.e).card
  let cost := J.card * (l:ℝ) * (70*log x - (1-exp (-1))*x^6)
  refine (union_bound (B := R * exp cost) ?_).trans ?_
  · intro f hf
    have hp (b : ℕ) (hb : b ∈ J) :
        ((extend f b).1 ⊆ u.nearRows t H G b ∧ (extend f b).1.card = (l+2)/3) ∧
        ((extend f b).2 ⊆ u.nearVars H b ∧ (extend f b).2.card = 3*l) := by
      rw [extend, dite_eq_left hb]
      have h := mem_product.mp (Fintype.mem_piFinset.mp hf ⟨b,hb⟩)
      exact ⟨mem_powersetCard.mp h.1, mem_powersetCard.mp h.2⟩
    exact fixed_marks r hd hn hh hH align hk hl (by linarith) hj
      (fun b => (extend f b).1) (fun b => (extend f b).2)
      (fun b hb => (hp b hb).1) (fun b hb => (hp b hb).2)
  · refine (mul_le_mul_of_nonneg_right
      (picks_card r hh (by omega) hH align hj (by linarith) hHG hG) (by positivity)).trans ?_
    rw [mul_left_comm, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (saving hw ha hx hm (by positivity)))
      (Nat.cast_nonneg _)

/-- All choices of near cuts, their marked rows and their omitted variables
    are charged under the original row law. The exponent also pays for a main
    description family of normalized mass at most exp(A W x). -/
theorem Valid.near_bound (v : u.Valid L d t h)
    (hd : 0 < d) (hn : 2*(d+t) ≤ n) (hh : 0 < h) (align : h ∣ H)
    (hw : 0 < W) (ha : 0 < A) (hx : 1000*(A+1000) ≤ x) (ht : (t:ℝ) ≤ W)
    (hH : 0 < H) (hk : n ≤ k*h) (hl : h*x^6 ≤ (l:ℝ)) (hHG : H ≤ G) (hG : (G:ℝ) ≤ 3*l*x^4) :
    ((u.nearBad t H P l G W x).card : ℝ) ≤
      (rowSamples u.V u.pool u.e).card * exp (-A*W*x-W) := by
  let I := (cuts t H P).powerset.filter fun J => W ≤ J.card * (l:ℝ) * x^4
  have hs : u.nearBad t H P l G W x ⊆ I.biUnion (fun J => fixedCuts u t H l G J x) := by
    intro w hw
    obtain ⟨hrow, J, hsub, hm, hmark⟩ := mem_filter.mp hw
    refine mem_biUnion.mpr ⟨J, mem_filter.mpr ⟨mem_powerset.mpr hsub,hm⟩, ?_⟩
    choose S hs hsize O ho hcard hhits using fun b : ↥J => hmark b.val b.property
    let f : Pick n k J := fun b => (S b, O b)
    refine mem_biUnion.mpr ⟨f, Fintype.mem_piFinset.mpr (fun b => mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨hs b,hsize b⟩, mem_powersetCard.mpr ⟨ho b,hcard b⟩⟩),
      mem_filter.mpr ⟨hrow, ?_⟩⟩
    intro b hb
    change ∀ j ∈ (extend f b).1, (((w j).1.val ∩ (extend f b).2).card : ℝ) ≤ 70*log x
    rw [extend, dite_eq_left hb]
    exact hhits ⟨b,hb⟩
  have hi : (I.card : ℝ) ≤ exp W := by
    have hc : (cuts t H P).card ≤ t := by
      rw [cuts, Nat.card_Ioc, Nat.sub_zero]
      exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ?_
    rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    refine (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ exp 1 from
      by linarith [add_one_le_exp 1]) _).trans ?_
    rw [← exp_nat_mul, mul_one]
    exact exp_le_exp.mpr ((Nat.cast_le.mpr hc).trans ht)
  obtain ⟨ω,B,idx,pos,a,hT,r⟩ := mem_detailed.mp v.1
  change u.T.card = d at hT
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ((union_bound (B :=
    (rowSamples u.V u.pool u.e).card * exp (-A*W*x-2*W)) ?_).trans ?_)
  · intro J hJ
    obtain ⟨hj,hm⟩ := mem_filter.mp hJ
    exact fixed_cuts r (by omega) (by omega) hh align hw ha hx hH hk hl hHG hG
      (mem_powerset.mp hj) hm
  · refine (mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq ?_
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring

end ProofComplexity.Records.Entry
