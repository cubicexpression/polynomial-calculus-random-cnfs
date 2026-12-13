module

public import ProofComplexity.Classify
public import ProofComplexity.FreshBound
public import ProofComplexity.FarBound
public import ProofComplexity.Closure

/-! The three exceptional sets at one scale and the unconditional Round 13 conclusion. -/
@[expose] public section
namespace ProofComplexity
open Finset Real Records
open scoped Classical
universe u

private theorem block_sizes {n k h l H P G : ℕ} {x W : ℝ}
    (s : ScaleBounds n k h l H P x W) (hG : G = 2*h*⌈x^10/2⌉₊)
    (hx : 1000 ≤ x) :
    h*x^6 ≤ (l:ℝ) ∧ l ≤ H ∧ H ≤ G ∧ 12*h+30*l ≤ G := by
  have hx1 : 1 ≤ x := by linarith
  have hle : l ≤ H := by
    rw [s.hl,s.hH]
    exact Nat.mul_le_mul_left _ (Nat.ceil_mono (pow_le_pow_right₀ hx1 (by decide)))
  have small : (h:ℝ)*x^6 ≤ l := by
    rw [s.hl,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have upper : (H:ℝ) ≤ 2*h*x^8 := by
    rw [s.hH,Nat.cast_mul]
    have hc : (⌈x^8⌉₊:ℝ) ≤ 2*x^8 := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ x^8),one_le_pow₀ (n := 8) hx1]
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) h)]
  obtain ⟨hl,_,hg,_⟩ := Entry.lengths s hG
  have hb : 42*H ≤ G := by
    have he : 84 ≤ x^2 := by nlinarith
    exact_mod_cast (show (42:ℝ)*H ≤ G by
      linarith only [upper,hg,mul_le_mul_of_nonneg_left he (show 0 ≤ (h:ℝ)*x^8 by positivity)])
  exact ⟨small,hle,by omega,by omega⟩

/-- Uniform in every record, including the active subset and all permitted pools. -/
theorem uniform_cut {A : ℝ} (ha : 0 < A) : CutEstimate A (100000*(A+1000)) := by
  intro n k L d t h l H P x W u g s hx v
  let G := 2*h*⌈x^10/2⌉₊
  have hx0 : 1000 ≤ x := by linarith
  have hh := g.pos.1
  have hk := g.hk
  have hn := hk.trans_le g.hn
  have hw : 0 < W := by rw [g.hw]; positivity
  have hk' : n ≤ k*h := by
    rw [mul_comm]
    exact_mod_cast (div_le_iff₀ (by positivity : (0:ℝ)<k)).mp
      (show (n:ℝ)/k ≤ h by rw [s.hh]; exact Nat.le_ceil _)
  obtain ⟨hl,_,hlo,hhi⟩ := Entry.lengths s (G := G) rfl
  obtain ⟨hsize,hlH,hHG,hG⟩ := block_sizes s (G := G) rfl hx0
  have hf := v.fresh_bound (P := P) g.hd g.half s g.hw g.ht ha hx
  have hd := v.far_bound g s ha hx (hh.trans_le hl) hlH hHG hG hlo
  have hr := v.near_bound (P := P) g.hd g.half hh (by rw [s.hH]; simp : h ∣ H) hw ha
    (by linarith) g.ht (hh.trans_le (hl.trans hlH)) hk' hsize hHG hhi
  have hsub := (card_le_card (Entry.classify v g s hx0 (G := G) rfl)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  refine (Nat.cast_le.mpr hsub).trans ?_
  rw [Nat.cast_add,Nat.cast_add]
  exact (add_le_add (add_le_add hf hd) hr).trans_eq (by ring)

/-- One event of probability tending to one for all fields. -/
theorem round_thirteen : Round13.{u} :=
  round13_of_cut (B := 1000000) le_rfl (by norm_num) (uniform_cut (by norm_num))

end ProofComplexity
