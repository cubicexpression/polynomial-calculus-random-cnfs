module
public import ProofComplexity.FarEvent
public import ProofComplexity.RetirePrice

/-! Counting the surviving cuts at one dyadic distance, Round 13 §5. -/

@[expose] public section
namespace ProofComplexity.Records.Entry
open Finset Real
open scoped Classical

abbrev Payload (n k : ℕ) := Finset (Index n k) × Finset (Fin n)
abbrev Plan (n k : ℕ) := ℕ → Payload n k

variable {n k t H l D r : ℕ} {W y : ℝ} {J C : Finset ℕ}
  {I : ℕ → Finset (Index n k)} {V : ℕ → Finset (Fin n)}

theorem card_spaced (hend : ∀ b ∈ J, b*H+D ≤ t)
    (hs : ∀ b ∈ J, ∀ c ∈ J, b<c → b*H+3*D ≤ c*H) : J.card*D ≤ t := by
  let intervals (b : ℕ) := Ioc (b*H) (b*H+D)
  have sub : J.biUnion intervals ⊆ Ioc 0 t := biUnion_subset.mpr
    fun b hb => Ioc_subset_Ioc (Nat.zero_le _) (hend b hb)
  have hd : (↑J : Set ℕ).PairwiseDisjoint intervals := by
    intro b hb c hc hne
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨_,_⟩ := mem_Ioc.mp hi
    obtain ⟨_,_⟩ := mem_Ioc.mp hi'
    rcases hne.lt_or_gt with h | h
    · have := hs _ hb _ hc h
      omega
    · have := hs _ hc _ hb h
      omega
  have h := card_le_card sub
  simpa only [card_biUnion hd, intervals, Nat.card_Ioc, Nat.add_sub_cancel_left,
    sum_const, smul_eq_mul, Nat.sub_zero] using h

def payloads (I : ℕ → Finset (Index n k)) (V : ℕ → Finset (Fin n)) (l b : ℕ) :=
  ((I b).powerset.filter fun S => S.card ≤ l) ×ˢ
    ((V b).powerset.filter fun Y => Y.card ≤ 5*l)

def place (f : ↥J → Payload n k) : Plan n k :=
  fun b => if hb : b ∈ J then f ⟨b,hb⟩ else (∅,∅)

/-- A cut out of the chosen subset carries no labels. The variable labels
    enumerate only the changes inside its distance window. -/
noncomputable def plans (C : Finset ℕ) (I : ℕ → Finset (Index n k))
    (V : ℕ → Finset (Fin n)) (l D : ℕ) (W : ℝ) : Finset (Plan n k) :=
  (C.powerset.filter fun J => (J.card:ℝ)*D ≤ W).biUnion fun J =>
    (Fintype.piFinset fun b : ↥J => payloads I V l b.val).image place

theorem mem_plans {f : Plan n k} (hJ : J ⊆ C) (hw : (J.card:ℝ)*D ≤ W)
    (ho : ∀ b ∉ J, f b = (∅,∅))
    (hi : ∀ b ∈ J, (f b).1 ⊆ I b ∧ (f b).1.card ≤ l)
    (hv : ∀ b ∈ J, (f b).2 ⊆ V b ∧ (f b).2.card ≤ 5*l) :
    f ∈ plans C I V l D W := by
  refine mem_biUnion.mpr ⟨J, mem_filter.mpr ⟨mem_powerset.mpr hJ,hw⟩,
    mem_image.mpr ⟨fun b => f b.val, Fintype.mem_piFinset.mpr ?_, ?_⟩⟩
  · intro b
    obtain ⟨hs,hc⟩ := hi b.val b.property
    obtain ⟨ht,he⟩ := hv b.val b.property
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hs,hc⟩,
      mem_filter.mpr ⟨mem_powerset.mpr ht,he⟩⟩
  · funext b
    unfold place
    split
    · rfl
    next hb => exact (ho _ hb).symm

private theorem payloads_card {b : ℕ} (hy : 1 ≤ y) (hd : (D:ℝ) = y*l)
    (hi : (I b).card ≤ 2*D) (hv : (V b).card ≤ 2*D) :
    ((payloads I V l b).card:ℝ) ≤ exp (l * (4+6*log y)) := by
  have hy0 : 0 < y := by linarith
  have cost {ι : Type} {S : Finset ι} (hs : S.card ≤ 2*D) (q : ℕ) :
      ((S.powerset.filter (fun B => B.card ≤ q)).card : ℝ) ≤ exp (q * log y + 2*l) := by
    refine (subset_price (q := q) hy (filter_subset _ _)
      (fun B hb => Nat.cast_le.mpr (mem_filter.mp hb).2)).trans (exp_le_exp.mpr ?_)
    refine add_le_add le_rfl ((div_le_iff₀ hy0).mpr ?_)
    have hs' : (S.card:ℝ) ≤ 2*D := by exact_mod_cast hs
    rw [hd] at hs'
    linarith
  rw [payloads, card_product, Nat.cast_mul]
  refine (mul_le_mul (cost hi l) (cost hv (5*l)) (by positivity) (by positivity)).trans_eq ?_
  rw [← exp_add]
  push_cast
  congr 1
  ring

private theorem band_price (hy : 1 ≤ y) (hr : (2:ℝ)^r ≤ y) (hw : 0 ≤ W) :
    W/y * (5+7*log y) ≤ 20*W*(3/4)^r := by
  have hy0 : 0 < y := by linarith
  have hs : 1 ≤ sqrt y := (le_sqrt zero_le_one hy0.le).mpr (by simpa)
  have hlo : log y ≤ 2*sqrt y := by
    have h := log_le_self (sqrt_nonneg y)
    rw [log_sqrt hy0.le] at h
    linarith
  have he : (4/3:ℝ)^r ≤ sqrt y := by
    apply (le_sqrt (by positivity) hy0.le).mpr
    rw [pow_right_comm]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (4/3:ℝ)^2 ≤ 2) _).trans hr
  have hgeom : 1 ≤ (3/4:ℝ)^r * sqrt y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (3/4:ℝ)^r))
    rw [← mul_pow]; norm_num
  calc
    _ ≤ W/y * (20*sqrt y) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 20*W/sqrt y := by
      have hpos : 0 < sqrt y := by positivity
      field_simp
      rw [sq_sqrt hy0.le]
    _ ≤ _ := (div_le_iff₀ (by positivity : 0 < sqrt y)).mpr
      (by linarith only [mul_le_mul_of_nonneg_left hgeom hw])

/-- At distance D, the cut spacing and the local alphabets suffice for a
    geometric price. The actual cuts, rather than any residue class, are encoded. -/
theorem plans_card (hl : 1 ≤ l) (hd : l ≤ D) (hr : 2^r*l ≤ D) (hc : (C.card:ℝ)*l ≤ W)
    (hi : ∀ b ∈ C, (I b).card ≤ 2*D) (hv : ∀ b ∈ C, (V b).card ≤ 2*D) :
    ((plans C I V l D W).card:ℝ) ≤ exp (20*W*(3/4)^r) := by
  let y := (D:ℝ)/l
  let F := C.powerset.filter fun J => (J.card:ℝ)*D ≤ W
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : 0 < (l:ℝ) := by linarith
  have hy : 1 ≤ y := (one_le_div hl0).mpr (by exact_mod_cast hd)
  have hy0 : 0 < y := by linarith
  have he : (D:ℝ) = y*l := (div_mul_cancel₀ _ hl0.ne').symm
  have hlog := log_nonneg hy
  have hC : (C.card:ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hl') hc
  have hw := (Nat.cast_nonneg (α := ℝ) C.card).trans hC
  have hf : (F.card:ℝ) ≤ exp (W/y * (1+log y)) := by
    have hq (J) (hj : J ∈ F) : (J.card:ℝ) ≤ W/y := by
      apply (le_div_iff₀ hy0).mpr
      have hle : y ≤ (D:ℝ) := (le_mul_of_one_le_right hy0.le hl').trans_eq he.symm
      exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg J.card)).trans
        (mem_filter.mp hj).2
    refine (subset_price hy (filter_subset _ _) hq).trans (exp_le_exp.mpr ?_)
    linarith only [div_le_div_of_nonneg_right hC hy0.le]
  have hJ (J : Finset ℕ) (hj : J ∈ F) :
      (((Fintype.piFinset fun b : ↥J => payloads I V l b.val).image place).card:ℝ) ≤
        exp (W/y * (4+6*log y)) := by
    obtain ⟨hJ,hjw⟩ := mem_filter.mp hj
    have hsub := mem_powerset.mp hJ
    refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun b _ =>
      payloads_card hy he (hi _ (hsub b.property)) (hv _ (hsub b.property))).trans ?_
    rw [prod_const, card_univ, Fintype.card_coe, ← exp_nat_mul, ← mul_assoc]
    apply exp_le_exp.mpr
    refine mul_le_mul_of_nonneg_right ((le_div_iff₀ hy0).mpr ?_) (by linarith only [hlog])
    rw [he] at hjw
    linarith only [hjw]
  have hband : (2:ℝ)^r ≤ y := (le_div_iff₀ hl0).mpr (by exact_mod_cast hr)
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ hJ).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hf (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [band_price hy hband hw])

end ProofComplexity.Records.Entry
