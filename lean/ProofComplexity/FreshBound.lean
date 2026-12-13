module
public import ProofComplexity.FreshEncode
public import ProofComplexity.ScaleCharges

/-! Round 13 §5. Pay for the fresh-index case uniformly over all spaced cut lists. -/
@[expose] public section
namespace ProofComplexity.Records
open Finset Real Cut
open scoped Classical

variable {n k d t h H P l L q m r Y b : ℕ} {W x A : ℝ} {u : Entry n k} {J : Finset ℕ}

namespace FreshList

private theorem payload_price (hk : 10 ≤ log k) (hkn : (n:ℝ)/k ≤ l)
    (hq : q ≤ n) (hm : m ≤ l) (hl : l ≤ 4*m) :
    (count n q m l b:ℝ) ≤ exp (72 * ↑(b*m:ℕ) * log k) := by
  have hk0 : 0 < k := by by_contra! hh; norm_num [Nat.eq_zero_of_le_zero hh] at hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk0
  have hp : 0 ≤ log k := by linarith
  have key {N a : ℕ} {F : Finset (Finset (Fin N))}
      (hN : N ≤ n) (hF : ∀ s ∈ F, s.card ≤ a) :
      (F.card:ℝ) ≤ exp (a*log k+l) := by
    have hs : F ⊆ univ.powerset := fun _ _ => mem_powerset.mpr (subset_univ _)
    refine (subset_price (q := (a:ℝ)) hk1 hs (fun s hs => by exact_mod_cast hF s hs)).trans
      (exp_le_exp.mpr (add_le_add_right ?_ _))
    rw [card_univ, Fintype.card_fin]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hN) (by positivity)).trans hkn
  have h1 : (q.choose m:ℝ) ≤ exp (m*log k+l) := by
    simpa using key (F := (univ : Finset (Fin q)).powersetCard m) (a := m)
      hq (fun _ h => (mem_powersetCard.mp h).2.le)
  have h2 (a : ℕ) : ((changes n a).card:ℝ) ≤ exp (a*log k+l) :=
    key le_rfl (fun _ h => mem_changes.mp h)
  rw [count, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul]
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul h1
    (mul_le_mul (h2 (4*l)) (h2 (5*l)) (by positivity) (by positivity))
    (by positivity) (by positivity)) b).trans ?_
  rw [← exp_add, ← exp_add, ← exp_nat_mul, Nat.cast_mul]
  apply exp_le_exp.mpr
  rw [Nat.cast_mul b m, show 72*(b*m:ℝ)*log k = (b:ℝ)*(72*m*log k) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  push_cast
  have hl' : (l:ℝ) ≤ 4*m := by exact_mod_cast hl
  have hm' : (m:ℝ) ≤ l := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) l),
    mul_le_mul_of_nonneg_right hm' hp, mul_le_mul_of_nonneg_right hl' hp,
    Nat.cast_nonneg (α := ℝ) l]

private theorem distinct_price (hn : 0 < n) (hk : 0 < k) (hp : 10 ≤ log k)
    (hkn : (n:ℝ)/k ≤ W) (hr : (r:ℝ) ≤ 20*log k) (hq : 0 < q) (hY : q ≤ Y) :
    (exp 1*n/q*(k.choose r * (2*exp 1)^r))^q ≤ exp (W + 50*Y*(log k)^2) := by
  have hp0 : 0 ≤ log k := by linarith
  have h1 : exp 1*n/q ≤ exp ((n:ℝ)/q/k + log k) := by
    rw [← log_le_iff_le_exp (by positivity),
      log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_exp]
    have ht := log_le_sub_one_of_pos (show (0:ℝ) < (n:ℝ)/q/k by positivity)
    rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity)] at ht
    linarith
  have h2 : (k.choose r:ℝ) * (2*exp 1)^r ≤ exp (r*(log k+2)) := by
    rw [exp_nat_mul, exp_add, exp_log (by positivity)]
    have h : 2*exp 1 ≤ exp 2 := by
      convert mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos 1).le using 1
      · norm_num
      · rw [← exp_add]; norm_num
    rw [mul_pow (k:ℝ)]
    exact mul_le_mul (show (k.choose r:ℝ) ≤ (k:ℝ)^r by exact_mod_cast Nat.choose_le_pow k r)
      (pow_le_pow_left₀ (by positivity) h _) (by positivity) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul h1 h2 (by positivity) (by positivity)) q).trans ?_
  rw [← exp_add, ← exp_nat_mul, exp_le_exp]
  have h3 : (q:ℝ)*((n:ℝ)/q/k) = n/(k:ℝ) := by field_simp
  have h4 : log k+r*(log k+2) ≤ 50*(log k)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ log k+2 by positivity)]
  linarith only [h3, hkn, mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) q),
    mul_le_mul_of_nonneg_right (show (q:ℝ) ≤ Y by exact_mod_cast hY) (sq_nonneg (log k))]

private theorem slack {Z p : ℝ} (hw : 0 ≤ W) (ha : 0 < A) (hx : 100000*(A+1000) ≤ x)
    (hp : x ≤ p) (hz : W*x^4 ≤ 8*Z) (hy : (Y:ℝ)*p^10 ≤ Z) :
    72*Y*p+(W+50*Y*p^2)-Z ≤ -A*W*x-W-W-W := by
  have hx' : 100 ≤ x := by linarith
  have hp' : 100 ≤ p := by linarith
  have hs : 2*(72*p+50*p^2) ≤ p^10 := by
    have hp2 := pow_le_pow_left₀ (by norm_num) hp' 2
    have hp8 := pow_le_pow_left₀ (by norm_num) hp' 8
    nlinarith only [mul_le_mul_of_nonneg_right hp8 (sq_nonneg p),
      mul_le_mul_of_nonneg_right hp' (show 0 ≤ p by linarith), hp2]
  have hs' : 16*(A*x+4) ≤ x^4 := by
    nlinarith only [hx', ha, mul_le_mul_of_nonneg_right hx (show 0 ≤ x by linarith),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx' 2) (sq_nonneg x)]
  linarith only [hz, hy, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) Y),
    mul_le_mul_of_nonneg_left hs' hw]

private theorem savings (s : ScaleBounds n k h l H P x W)
    (hlarge : W ≤ (b:ℝ)*l*x^4)
    (hthin : b*H ≤ 2*P*J.card) (hl : l ≤ 4*m) :
    W*x^4 ≤ 8*((↑(J.card*m:ℕ):ℝ)*k*P/n) ∧
      (↑(J.card*m:ℕ):ℝ)*(log k)^10 ≤ (↑(J.card*m:ℕ):ℝ)*k*P/n := by
  have hk := s.hk
  have hn := hk.trans_le s.hn
  have hx : 0 < x := by linarith [s.hx]
  have hh : (n:ℝ) ≤ h*(k:ℝ) := (div_le_iff₀ (by positivity : (0:ℝ)<k)).mp
    (by rw [s.hh]; exact Nat.le_ceil _)
  have hn' : x^8*n ≤ (H:ℝ)*k := by
    have hH : h*x^8 ≤ (H:ℝ) := by
      rw [s.hH, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ x^8 by positivity),
      mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) k)]
  have hp' : (log k)^10*n ≤ (P:ℝ)*k := by
    have hp : h*(log k)^10 ≤ (P:ℝ) := by
      rw [s.hP, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (log k)^10 by positivity),
      mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) k)]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor
  · have ht : (b:ℝ)*H ≤ 2*P*(J.card:ℝ) := by exact_mod_cast hthin
    have hl' : (l:ℝ) ≤ 4*m := by exact_mod_cast hl
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hlarge (show 0 ≤ x^4*n by positivity),
      mul_le_mul_of_nonneg_left hn' (show 0 ≤ (b:ℝ)*l by positivity),
      mul_le_mul_of_nonneg_right ht (show 0 ≤ (l:ℝ)*k by positivity),
      mul_le_mul_of_nonneg_left hl' (show 0 ≤ (P:ℝ)*J.card*k by positivity)]
  · linarith only [mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg (α := ℝ) (J.card*m))]


private theorem one_count (s : ScaleBounds n k h l H P x W) (he : ∀ j, u.e j ≤ k)
    (hW : 0 ≤ W) (hkn : (n:ℝ)/k ≤ W) (hkl : (n:ℝ)/k ≤ l)
    (hA : 0 < A) (hx : 100000*(A+1000) ≤ x)
    (hm : m ≤ l) (hl : l ≤ 4*m) (hr : (r:ℝ) ≤ 20*log k)
    (hlarge : W ≤ (b:ℝ)*l*x^4) (hthin : b*H ≤ 2*P*J.card)
    (hY : J.card*m ≤ n) (hq : q ∈ Ioc 0 (J.card*m)) :
    ((event u d t l H P m q r J).card : ℝ) ≤
      (rowSamples u.V u.pool u.e).card * exp (-A*W*x-W-W-W) := by
  have hp : 100 ≤ log k := by linarith [s.hp]
  have hp' : 10 ≤ log k := by linarith
  have hk := s.hk
  have hr' : r ≤ k := by
    have hl := quadratic_le_exp_of_nonneg (show 0 ≤ log k by linarith)
    rw [exp_log (by positivity)] at hl
    have : (r:ℝ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨hq0,hq'⟩ := mem_Ioc.mp hq
  obtain ⟨hz,hy⟩ := savings s hlarge hthin hl
  have ha := payload_price (b := J.card) hp' hkl (hq'.trans hY) hm hl
  have hb := distinct_price (s.hk.trans_le s.hn) hk hp' hkn hr hq0 hq'
  refine (event_card he (s.hk.trans_le s.hn) hr' hq0).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ (rowSamples u.V u.pool u.e).card))
    hb (by positivity) (by positivity)) (exp_pos _).le).trans ?_
  rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  rw [neg_mul, neg_mul, neg_div, ← add_assoc, ← sub_eq_add_neg]
  exact slack hW hA hx s.hp hz hy

private theorem sum_union {ι σ : Type} [DecidableEq σ] (I : Finset ι) (f : ι → Finset σ)
    {N z : ℝ} (hN : 0 ≤ N) (hc : (I.card : ℝ) ≤ exp W)
    (hf : ∀ i ∈ I, ((f i).card:ℝ) ≤ N * exp (z-W)) :
    ((I.biUnion f).card:ℝ) ≤ N * exp z := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ hf).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ N*exp (z-W))).trans_eq ?_
  rw [mul_left_comm, ← exp_add, add_sub_cancel]

end FreshList

open FreshList

/-- Per-description union over all thinned cut sets and all counts of distinct
    fresh draws. The matching is not included in the conditioning. -/
theorem Entry.Valid.fresh_bound (v : u.Valid L d t h) (hd : 0 < d)
    (half : 2*(d+t) ≤ n) (s : ScaleBounds n k h l H P x W)
    (hw : W = (n:ℝ)/sqrt k) (ht : (t:ℝ) ≤ W)
    (hA : 0 < A) (hx : 100000*(A+1000) ≤ x) :
    (((rowSamples u.V u.pool u.e).filter (u.manyFresh d t H P l W x)).card : ℝ) ≤
      (rowSamples u.V u.pool u.e).card * exp (-A*W*x-W) := by
  have hn : 0 < n := by omega
  have hk := s.hk
  have h1 : 1 ≤ x := by linarith [s.hx]
  have h2 := h1.trans s.hp
  have hW : 0 < W := by rw [hw]; positivity
  have hkn : (n:ℝ)/k ≤ W := by
    rw [hw]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [show (1:ℝ) ≤ k by exact_mod_cast hk]⟩)
  have hh : 0 < h := by rw [s.hh]; exact Nat.ceil_pos.mpr (by positivity)
  have hhl : h ≤ l := by
    rw [s.hl]
    exact Nat.le_mul_of_pos_right _ (Nat.ceil_pos.mpr (pow_pos (zero_lt_one.trans_le h1) _))
  have hlH : l ≤ H := by
    rw [s.hl, s.hH]
    exact Nat.mul_le_mul_left _ (Nat.ceil_mono (pow_le_pow_right₀ h1 (by decide)))
  have hHP : H ≤ P := by
    rw [s.hH, s.hP]
    exact Nat.mul_le_mul_left _ (Nat.ceil_mono
      ((pow_le_pow_left₀ (zero_le_one.trans h1) s.hp _).trans (pow_le_pow_right₀ h2 (by decide))))
  have hkl : (n:ℝ)/k ≤ l := (show (n:ℝ)/k ≤ h by rw [s.hh]; exact Nat.le_ceil _).trans
    (by exact_mod_cast hhl)
  have hl := hh.trans_le hhl
  have hH := hl.trans_le hlH
  have he : ∀ j, u.e j ≤ k := by
    obtain ⟨_, _, _, _, _, _, r⟩ := mem_detailed.mp v.1
    exact r.count_le
  let m := ⌈(l:ℝ)/4⌉₊
  have hm : m ≤ l := Nat.ceil_le.mpr (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have hl' : l ≤ 4*m := by
    have ht : (l:ℝ)/4 ≤ m := Nat.le_ceil _
    exact_mod_cast (show (l:ℝ) ≤ 4*m by linarith)
  have hm' : 0 < m := by omega
  let r := ⌊20*log k⌋₊
  have hr : (r:ℝ) ≤ 20*log k := Nat.floor_le (by linarith)
  let F := (cuts t H P).powerset.filter fun J =>
    ∃ b : ℕ, W ≤ (b:ℝ)*l*x^4 ∧ b*H ≤ 2*P*J.card
  let E (J : Finset ℕ) := (Ioc 0 (J.card*m)).biUnion (fun q => event u d t l H P m q r J)
  have cover : (rowSamples u.V u.pool u.e).filter (u.manyFresh d t H P l W x) ⊆ F.biUnion E := by
    intro ω hω
    obtain ⟨hs, J, hJ, hb, hω⟩ := mem_filter.mp hω
    obtain ⟨T,hT,hthin,gap⟩ := thin_cuts J hH hHP
    have hb' : 0 < J.card := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, zero_mul, zero_mul] at hb
      exact (not_le_of_gt hW) hb
    have hT' : 0 < T.card := by
      have hpos := (Nat.mul_pos hb' hH).trans_le hthin
      exact Nat.pos_of_mul_pos_left hpos
    refine mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (hT.trans hJ),
      J.card, hb, hthin⟩, ?_⟩
    exact event_cover v hh hH (hlH.trans hHP) half hn (hT.trans hJ) gap rfl
      (Nat.mul_pos hT' hm') hs (fun b h => hω b (hT h))
  have hc : (cuts t H P).card * H ≤ t := by
    rw [cuts, Nat.card_Ioc, Nat.sub_zero]
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hc' : ((cuts t H P).card:ℝ) ≤ W := by
    have hu := (Nat.le_mul_of_pos_right _ hH).trans hc
    exact (show ((cuts t H P).card:ℝ) ≤ t by exact_mod_cast hu).trans ht
  have hf : (F.card:ℝ) ≤ exp W := by
    refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ?_
    rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    refine (pow_le_pow_left₀ (by norm_num) h2 _).trans ?_
    rw [← exp_nat_mul, mul_one]
    exact exp_le_exp.mpr hc'
  refine (Nat.cast_le.mpr (card_le_card cover)).trans
    (sum_union F E (by positivity) hf ?_)
  intro J hJ
  obtain ⟨hsub, b, hlarge, hthin⟩ := mem_filter.mp hJ
  have hY : J.card*m ≤ t :=
    (Nat.mul_le_mul (card_le_card (mem_powerset.mp hsub)) (hm.trans hlH)).trans hc
  have hy : ((Ioc 0 (J.card*m)).card:ℝ) ≤ exp W := by
    rw [Nat.card_Ioc, Nat.sub_zero]
    exact (show (↑(J.card*m:ℕ):ℝ) ≤ t by exact_mod_cast hY).trans
      (ht.trans (by linarith [add_one_le_exp W]))
  exact sum_union _ _ (by positivity) hy fun q hq =>
    one_count s he hW.le hkn hkl hA hx hm hl' hr hlarge hthin (hY.trans (by omega)) hq

end ProofComplexity.Records
