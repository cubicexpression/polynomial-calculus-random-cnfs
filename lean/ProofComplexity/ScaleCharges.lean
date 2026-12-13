module

public import ProofComplexity.RetirePrice
public import ProofComplexity.Iteration

/-! Rounding, pool sizes and absolute charges for each scale in Round 13 §6. -/

@[expose] public section
namespace ProofComplexity
open Real

structure ScaleBounds (n k h l H P : ℕ) (x W : ℝ) : Prop where
  hk : 0 < k
  hn : k ≤ n
  hx : 10 ≤ x
  hp : x ≤ log k
  hh : h = ⌈(n:ℝ)/k⌉₊
  hl : l = h*⌈x^6⌉₊
  hH : H = h*⌈x^8⌉₊
  hP : P = h*⌈(log k)^10⌉₊
  hw : h*(log k)^12 ≤ W/10

noncomputable def scalePrice (k : ℕ) (x : ℝ) (first : Prop) [Decidable first] : ℝ :=
  if first then 3*k else 10000*x^8

namespace ScaleBounds
variable {n k h l H P t b q : ℕ} {x W B : ℝ} {first : Prop} [Decidable first]

private theorem rounded {z : ℝ} {m : ℕ} (hm : m = h*⌈z⌉₊) (hz : 1 ≤ z) :
    h*z ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*h*z := by
  rw [hm, Nat.cast_mul]
  have hr : (⌈z⌉₊:ℝ) ≤ 2*z := by linarith [Nat.ceil_lt_add_one (show 0 ≤ z by linarith)]
  exact ⟨mul_le_mul_of_nonneg_left (Nat.le_ceil z) (by positivity),
    (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) h)).trans_eq (by ring)⟩

variable (s : ScaleBounds n k h l H P x W)
include s

private theorem lengths :
    h*x^6 ≤ (l:ℝ) ∧ (l:ℝ) ≤ 2*h*x^6 ∧ h*x^8 ≤ (H:ℝ) ∧ (H:ℝ) ≤ 2*h*x^8 := by
  have h1 : 1 ≤ x := by linarith [s.hx]
  obtain ⟨a, b⟩ := rounded s.hl (one_le_pow₀ h1)
  exact ⟨a, b, rounded s.hH (one_le_pow₀ h1)⟩

private theorem block_total (ht : (t:ℝ) ≤ W) :
    (↑(t/H:ℕ) : ℝ) * l * x^2 ≤ 2*W := by
  obtain ⟨_, hl, hH, _⟩ := s.lengths
  have hratio : (l:ℝ) * x^2 ≤ 2*H := by
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg x), hH]
  have hdiv : (↑(t/H:ℕ) : ℝ) * H ≤ t := by exact_mod_cast Nat.div_mul_le_self t H
  linarith only [mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg (α := ℝ) (t/H)), hdiv, ht]

/-- Includes the terminal segment, successful blocks and clause endpoints. -/
theorem retired (ht : (t:ℝ) ≤ W) (hb : (b:ℝ)*l*x^4 ≤ 4*W)
    (hq : q ≤ b*H + (2*P+H) + (t/H)*(4*l)) :
    (q:ℝ) ≤ 20*W/x^2 := by
  obtain ⟨hl, _, _, hH⟩ := s.lengths
  have hx : 1 ≤ x := by linarith [s.hx]
  have hp : 1 ≤ log k := hx.trans s.hp
  have hP := (rounded s.hP (one_le_pow₀ hp)).2
  have hratio : (H:ℝ) ≤ 2*l*x^2 := by
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg x), hH]
  have hb' : (b:ℝ)*H*x^2 ≤ 8*W := by
    linarith only [mul_le_mul_of_nonneg_left hratio (show 0 ≤ (b:ℝ)*x^2 by positivity), hb]
  have htail : (2*(P:ℝ)+H)*x^2 ≤ W := by
    have hm := (pow_le_pow_left₀ (by linarith : 0 ≤ x) s.hp 8).trans
      (pow_le_pow_right₀ hp (by decide : 8 ≤ 10))
    have h1 : (2*(P:ℝ)+H) ≤ 6*h*(log k)^10 := by
      linarith only [hP, hH, mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) h)]
    have h2 := mul_le_mul h1 (pow_le_pow_left₀ (by linarith) s.hp 2)
      (sq_nonneg x) (by positivity)
    linarith only [h2, s.hw, show 0 ≤ (h:ℝ)*(log k)^12 by positivity]
  have ht' : 0 ≤ W := (Nat.cast_nonneg (α := ℝ) t).trans ht
  have hqr : (q:ℝ) ≤ b*(H:ℝ) + (2*(P:ℝ)+H) + (↑(t/H:ℕ):ℝ)*(4*l) := by exact_mod_cast hq
  rw [le_div_iff₀ (pow_pos (by linarith : 0 < x) 2)]
  linarith only [mul_le_mul_of_nonneg_right hqr (sq_nonneg x), hb', htail, s.block_total ht, ht']

private theorem h_bounds : (n:ℝ) ≤ h*(k:ℝ) ∧ h*(k:ℝ) ≤ 2*n := by
  have hk : (0:ℝ) < k := by exact_mod_cast s.hk
  have hn : (k:ℝ) ≤ n := by exact_mod_cast s.hn
  have hn' := (one_le_div hk).mpr hn
  rw [s.hh]
  refine ⟨(div_le_iff₀ hk).mp (Nat.le_ceil _), (le_div_iff₀ hk).mp ?_⟩
  rw [mul_div_assoc]
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)/k by positivity)]

/-- At the first scale all n variables are available. -/
theorem initial (hf : first) : (n:ℝ) ≤ scalePrice k x first * l := by
  have hl : (h:ℝ) ≤ l := (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by linarith [s.hx] : 1 ≤ x))).trans s.lengths.1
  rw [scalePrice, ite_eq_left hf]
  linarith [s.h_bounds.1, mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) k),
    show (0:ℝ) ≤ l*(k:ℝ) by positivity]

/-- At later scales the previous block size controls both the union of two
    old pools for endpoint selection and the cost of a single exception. -/
theorem previous (hf : ¬first) :
    let l' := h*⌈(2*x)^6⌉₊
    let H' := h*⌈(2*x)^8⌉₊
    2*((H':ℝ)+4*l') ≤ scalePrice k x first * l ∧
      3*k*((H':ℝ)+4*l')/n ≤ scalePrice k x first := by
  intro l' H'
  have hx : 1 ≤ x := by linarith [s.hx]
  have h2 : 1 ≤ 2*x := by linarith
  have hsum : (H':ℝ)+4*l' ≤ 1024*h*x^8 := by
    have hl := (rounded (h := h) (show l' = _ from rfl) (one_le_pow₀ (n := 6) h2)).2
    have hH := (rounded (h := h) (show H' = _ from rfl) (one_le_pow₀ (n := 8) h2)).2
    linarith only [hl, hH, mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 6 ≤ 8))
      (Nat.cast_nonneg (α := ℝ) h)]
  have hl : (h:ℝ) ≤ l := (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ hx)).trans s.lengths.1
  rw [scalePrice, ite_eq_right hf]
  constructor
  · linarith only [hsum, mul_le_mul_of_nonneg_right hl (show 0 ≤ x^8 by positivity),
      show 0 ≤ (l:ℝ)*x^8 by positivity]
  · have hn : 0 < n := s.hk.trans_le s.hn
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right s.h_bounds.2 (show 0 ≤ x^8 by positivity),
      show 0 ≤ (n:ℝ)*x^8 by positivity]

theorem price_one (first : Prop) [Decidable first] : 1 ≤ scalePrice k x first := by
  rw [scalePrice]
  split
  · have : (1:ℝ) ≤ k := by exact_mod_cast s.hk
    linarith
  · linarith [one_le_pow₀ (n := 8) (by linarith [s.hx] : 1 ≤ x)]

private theorem log_one : 1 ≤ log x := by
  have hl := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at hl
  have he := log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ x by linarith [s.hx])
  rw [log_pow] at he
  norm_num at he hl
  linarith

private theorem first_log (hf : first) (he : x = log k) :
    log (scalePrice k x first) ≤ 2*x := by
  have hk := s.hk
  rw [scalePrice, ite_eq_left hf, log_mul (by norm_num) (by positivity)]
  linarith [s.hx, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

private theorem later_log (hf : ¬first) : log (scalePrice k x first) ≤ 12*log x := by
  have hx : 0 < x := by linarith [s.hx]
  have h4 := log_le_log (by norm_num : (0:ℝ) < 10000)
    (show (10000:ℝ) ≤ x^4 by
      exact (by norm_num : (10000:ℝ) ≤ 10^4).trans (pow_le_pow_left₀ (by norm_num) s.hx 4))
  rw [scalePrice, ite_eq_right hf, log_mul (by norm_num) (by positivity), log_pow]
  rw [log_pow] at h4
  push_cast at h4 ⊢
  linarith

/-- The current price of every active exception can be paid without using
    the terminal scale in the absolute coefficient. -/
theorem active (hB : 1000000 ≤ B) (hf : first → x = log k) :
    924*W*log (scalePrice k x first) ≤ B*W*x := by
  have hx : 0 < x := by linarith [s.hx]
  have hw : 0 ≤ W := by linarith [s.hw, show 0 ≤ (h:ℝ)*(log k)^12 by positivity]
  have hy : log (scalePrice k x first) ≤ 12*x := by
    by_cases ht : first
    · linarith [s.first_log ht (hf ht)]
    · linarith [s.later_log ht, log_le_self hx.le]
  linarith only [mul_le_mul_of_nonneg_left hy hw,
    mul_le_mul_of_nonneg_right (show 924*12 ≤ B by linarith) (mul_nonneg hw hx.le)]

/-- A single summable charge for all choices of new retired indices, all
    block covers, and the last exception prices of those newly retired. -/
theorem charge (ht : (t:ℝ) ≤ W) (hB : 1000000 ≤ B) (hf : first → x = log k) :
    let y := scalePrice k x first
    41*W*log x/x^2 + (↑(t/H:ℕ):ℝ)*l*(1+4*log y) + (1820*W*log x/x^2)*log y ≤
      B*W*((log x)^2/x^2 + if first then 1 else 0) := by
  intro y
  have hx : 0 < x := by linarith [s.hx]
  have hw := (Nat.cast_nonneg (α := ℝ) t).trans ht
  have hy : 0 ≤ log y := log_nonneg (s.price_one first)
  have h1 := s.log_one
  have h2 := log_le_self hx.le
  have h3 := mul_le_mul_of_nonneg_right (s.block_total ht)
    (show 0 ≤ 1+4*log y by positivity)
  calc
    _ ≤ W*(41*log x + 2*(1+4*log y) + 1820*log x*log y)/x^2 := by
      field_simp
      linarith only [h3]
    _ ≤ B*W*((log x)^2/x^2 + if first then 1 else 0) := by
      rw [mul_div_assoc, mul_comm B W, mul_assoc W B]
      apply mul_le_mul_of_nonneg_left _ hw
      have hb : 0 ≤ B := by linarith
      by_cases hi : first
      · rw [ite_eq_left hi]
        have hu : log y ≤ 2*x := s.first_log hi (hf hi)
        have h4 := mul_le_mul h2 hu hy hx.le
        field_simp
        linarith only [h4, hu, h2, h1, mul_le_mul_of_nonneg_right (show 1 ≤ x by linarith) hx.le,
          mul_le_mul_of_nonneg_right hB (sq_nonneg x), mul_nonneg hb (sq_nonneg (log x))]
      · rw [ite_eq_right hi, add_zero]
        have hu : log y ≤ 12*log x := s.later_log hi
        have hl : 0 ≤ log x := by linarith
        field_simp
        linarith only [hu, h1, mul_le_mul_of_nonneg_left hu hl, mul_le_mul_of_nonneg_left h1 hl,
          mul_le_mul_of_nonneg_right hB (sq_nonneg (log x))]

end ScaleBounds
end ProofComplexity
