module
public import ProofComplexity.Latest

/-! A direct induction over the description tree. We sum over all choices,
    conditioning only on fixed row events. -/
@[expose] public section
namespace ProofComplexity.Records
open Finset Real
open scoped Classical

variable {n k h t d L l H P : ℕ} {B x W X : ℝ} {u : Entry n k}
    {first : Prop} [Decidable first]

structure Regime (n k L d t h : ℕ) (W : ℝ) : Prop where
  hk : 0 < k
  hn : k ≤ n
  hd : 0 < d
  half : 2*(d+t) ≤ n
  hu : n^2 ≤ 3*d*(n-k)
  hh : h = ⌈(n:ℝ)/k⌉₊
  hw : W = (n:ℝ)/sqrt k
  ht : (t:ℝ) ≤ W
  hL : (L:ℝ) ≤ 11/10*W
  room : 2*L ≤ h*k^2
  tail : h*(log k)^12 ≤ W/10

def Entry.realises (u : Entry n k) (L t h : ℕ) (ω : Sample n k)
    (F : Finset (Clause (Fin n))) (idx : ℕ → Index n k) (pos : ℕ → Fin n) :=
  F ⊆ formula ω ∧ L < F.card ∧ F.card ≤ 2*L ∧ ¬ Removable F u.T ∧
    ∃ a, Description ω F u.T L t h idx pos a u.e u.V

noncomputable def Entry.live (u : Entry n k) (L t h : ℕ) :=
  (rowSamples u.V u.pool u.e).filter fun ω => ∃ F idx pos, u.realises L t h ω F idx pos

noncomputable def Entry.excess (u : Entry n k) (L t h l H P : ℕ) (W x : ℝ) :=
  (rowSamples u.V u.pool u.e).filter fun ω => ∃ F idx pos, u.realises L t h ω F idx pos ∧
    4*W < ((successes ω F u.T idx pos u.A t H P l).card:ℝ)*l*x^4

/-- Per-description form of the uniform cut estimate in §5. -/
def CutEstimate (B X : ℝ) :=
  ∀ {n k L d t h l H P : ℕ} {x W : ℝ} {u : Entry n k}, Regime n k L d t h W →
    ScaleBounds n k h l H P x W → X ≤ x → u.Valid L d t h →
    ((u.excess L t h l H P W x).card:ℝ) ≤
      (rowSamples u.V u.pool u.e).card * (3 * exp (-B*W*x-W))

theorem Regime.pos (g : Regime n k L d t h W) : 0 < h ∧ d+t < n := by
  have := g.hd
  have := g.half
  have := g.hk
  have hn := g.hk.trans_le g.hn
  exact ⟨by rw [g.hh]; exact Nat.ceil_pos.mpr (by positivity), by omega⟩

theorem Regime.bounds (g : Regime n k L d t h W) (hx : 10 ≤ x) (hp : x ≤ log k) :
    ScaleBounds n k h (h*⌈x^6⌉₊) (h*⌈x^8⌉₊) (h*⌈(log k)^10⌉₊) x W :=
  ⟨g.hk,g.hn,hx,hp,g.hh,rfl,rfl,rfl,g.tail⟩

theorem Entry.Valid.split (v : u.Valid L d t h) (g : Regime n k L d t h W)
    (s : ScaleBounds n k h l H P x W) :
    u.live L t h ⊆ u.excess L t h l H P W x ∪
      (u.options t H P l W x).biUnion fun c => (u.child c).live L t h := by
  obtain ⟨hh,hn⟩ := g.pos
  have hH : 0 < H := by
    have hx : 0 < x := by linarith [s.hx]
    rw [s.hH]
    positivity
  intro ω hω
  obtain ⟨hs,F,idx,pos,hr⟩ := mem_filter.mp hω
  by_cases he : 4*W < ((successes ω F u.T idx pos u.A t H P l).card:ℝ)*l*x^4
  · exact mem_union_left _ (mem_filter.mpr ⟨hs,F,idx,pos,hr,he⟩)
  obtain ⟨a,r⟩ := hr.2.2.2.2
  have hd := (v.rows hh hn).1
  obtain ⟨c,hc,hnew⟩ := Entry.propagate r hh (by rw [hd]; exact hn) hH (by rw [s.hH]; simp)
    v.2 hs (P := P) (l := l) (fun _ hq => s.retired g.ht (le_of_not_gt he) hq)
  exact mem_union_right _ (mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨hnew,F,idx,pos,hr⟩⟩)

private theorem pool_price (g : Regime n k L d t h W) (s : ScaleBounds n k h l H P x W)
    (hg : ¬first → u.grouped (h*⌈(2*x)^8⌉₊) (h*⌈(2*x)^6⌉₊)) :
    u.priced (scalePrice k x first) ∧
      ∀ b ∈ cuts t H P, ((u.available H b).card:ℝ) ≤ scalePrice k x first*l := by
  have hx : 0 < x := by linarith [s.hx]
  have hh := g.pos.1
  have hn := g.hk.trans_le g.hn
  by_cases hf : first
  · constructor
    · intro j _
      rw [scalePrice, ite_eq_left hf]
      have hj : (u.pool j).card ≤ n := by simpa using card_le_univ (u.pool j)
      exact (div_le_iff₀ (by positivity)).mpr (by gcongr)
    · intro b _
      exact le_trans (Nat.cast_le.mpr (show (u.available H b).card ≤ n by
        simpa using card_le_univ (u.available H b))) (s.initial hf)
  · obtain ⟨hm,hp⟩ := s.previous hf
    constructor
    · intro j hj
      obtain ⟨Q,hQ,hc⟩ := hg hf
      rw [hQ _ hj]
      refine le_trans ?_ hp
      rw [← Nat.cast_ofNat (n := 4), ← Nat.cast_mul, ← Nat.cast_add]
      gcongr
      apply hc
    · intro b _
      have hle : H ≤ h*⌈(2*x)^8⌉₊ := by
        rw [s.hH]
        gcongr
        linarith
      have ha := (hg hf).available (by positivity) hle b
      refine le_trans ?_ hm
      exact_mod_cast ha

private theorem final_price (s : ScaleBounds n k h l H P x W) (hg : u.grouped H l) :
    u.priced (scalePrice k x False) := by
  intro j hj
  have hx : 0 < x := by linarith [s.hx]
  obtain ⟨Q,hQ,hc⟩ := hg
  rw [hQ _ hj]
  refine le_trans ?_ (s.previous (first := False) id).2
  have hle : H+4*l ≤ h*⌈(2*x)^8⌉₊+4*(h*⌈(2*x)^6⌉₊) := by
    rw [s.hH,s.hl]
    gcongr <;> linarith
  have he := (hc ((u.endpoint j-1)/H+1)).trans hle
  have he' := Nat.cast_le (α := ℝ) |>.mpr he
  push_cast at he' ⊢
  gcongr


private theorem combine {a c z Z U : ℝ} (hu : 0 ≤ U) (ha : a ≤ U * 3)
    (hc : c ≤ U * exp z) (hz : 0 ≤ z) (hZ : z+3 ≤ Z) :
    a + c ≤ U * exp Z := by
  refine (add_le_add ha hc).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hu
  refine le_trans ?_ (exp_le_exp.mpr hZ)
  rw [exp_add]
  nlinarith only [mul_le_mul_of_nonneg_left (add_one_le_exp 3) (exp_pos z).le,
    one_le_exp hz]

private theorem budget (hx : 10 ≤ x) (hw : x ≤ W) (hB : 1000000 ≤ B) (X f : ℝ) :
    B*W*((log x)^2/x^2+f) + B*W*(2*X+2-20/x) + 3 ≤
      B*W*(2*X+2-10/x+f) := by
  have hx' : 0 < x := by linarith
  have h1 := log_le_self (sqrt_nonneg x)
  rw [log_sqrt hx'.le] at h1
  have h2 := pow_le_pow_left₀ (by have := log_nonneg (by linarith : 1 ≤ x); positivity) h1 2
  rw [sq_sqrt hx'.le] at h2
  have hw' : 0 ≤ W := by linarith
  have hb : 0 ≤ B := by linarith
  have h3 : (log x)^2/x^2 ≤ 4/x := by field_simp; linarith
  have h4 : x ≤ B*W := hw.trans (le_mul_of_one_le_left hw' (by linarith))
  have h5 : 1 ≤ B*W/x := (one_le_div hx').mpr h4
  simp only [div_eq_mul_inv] at h3 h5 ⊢
  linarith only [mul_le_mul_of_nonneg_left h3 (mul_nonneg hb hw'), h5]

/-- Sum the actual compatible samples, using the product law only for the
    three test bounds and at the terminal layer. The previous restrictions
    are never charged again on active rows. -/
theorem Entry.Valid.tree (g : Regime n k L d t h W) (hX : 10 ≤ X)
    (cut : CutEstimate B X) (hB : 1000000 ≤ B)
    (m : ℕ) (hm : x < 2^m * X) (hx : X ≤ x) (hp : x ≤ log k)
    (v : u.Valid L d t h) (hf : first → x = log k)
    (hg : ¬first → u.grouped (h*⌈(2*x)^8⌉₊) (h*⌈(2*x)^6⌉₊)) :
    ((u.live L t h).card:ℝ) ≤ u.saved *
      exp (B*W*(2*X+2-10/x + if first then 1 else 0)) := by
  induction m generalizing x u first with
  | zero => rw [pow_zero, one_mul] at hm; exact (hm.not_ge hx).elim
  | succ m ih =>
    let l := h*⌈x^6⌉₊
    let H := h*⌈x^8⌉₊
    let P := h*⌈(log k)^10⌉₊
    have s : ScaleBounds n k h l H P x W := g.bounds (hX.trans hx) hp
    obtain ⟨hh,hn⟩ := g.pos
    have hx0 : 0 < x := by linarith
    have hb : 0 ≤ B := by linarith
    have hw : x ≤ W := by
      have h1 : log k ≤ (log k)^12 := by
        simpa using pow_le_pow_right₀ (by linarith : 1 ≤ log k) (show 1 ≤ 12 by decide)
      have h2 := le_mul_of_one_le_left (show 0 ≤ (log k)^12 by positivity)
        (by exact_mod_cast hh : (1:ℝ) ≤ h)
      linarith [g.tail]
    have hw' : 0 ≤ W := by linarith
    have hH : 0 < H := by unfold H; positivity
    have align : h ∣ H := dvd_mul_right _ _
    obtain ⟨pr,hp'⟩ := pool_price g s hg
    have hbads : ((u.excess L t h l H P W x).card:ℝ) ≤ u.saved * 3 := by
      refine (cut g s hx v).trans ((mul_le_mul_of_nonneg_right
        (v.mass hh hn g.hu g.hL s hB hf pr) (by positivity)).trans ?_)
      rw [mul_assoc, mul_left_comm (exp _), ← exp_add]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by norm_num)
        (exp_le_one_iff.mpr (by linarith))) u.saved_nonneg
    let Z := u.options t H P l W x
    let A := B*W*(2*X+2-20/x)
    have hm2 : 20/x ≤ 2 := (div_le_iff₀ hx0).mpr (by linarith)
    have children (c : Choice n k t H P) (hc : c ∈ Z) :
        (((u.child c).live L t h).card:ℝ) ≤ (u.child c).saved * exp A := by
      have hc' := v.child_grouped hh hn hH align hc
      by_cases stop : x/2 < X
      · refine (Nat.cast_le.mpr (card_filter_le _ _)).trans
          (((v.child c).mass hh hn g.hu g.hL s hB (first := False) (fun h => h.elim)
            (final_price s hc')).trans ?_)
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by linarith : x ≤ 2*X+2-20/x)
            (by positivity))) (u.child c).saved_nonneg
      · have hal : x/2 < 2^m * X := by rw [pow_succ] at hm; linarith
        have hg' : ¬False → (u.child c).grouped (h*⌈(2*(x/2))^8⌉₊) (h*⌈(2*(x/2))^6⌉₊) := by
          rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
          exact fun _ => hc'
        have h := ih hal (le_of_not_gt stop) (by linarith) (v.child c)
          (first := False) (fun h => h.elim) hg'
        simpa only [A, ite_false, add_zero, show 10/(x/2) = 20/x by ring] using h
    have hsub := (card_le_card (v.split g s)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    refine (Nat.cast_le.mpr hsub).trans ?_
    rw [Nat.cast_add, Nat.cast_sum]
    have hc := (sum_le_sum children)
    rw [← sum_mul] at hc
    have hs := hc.trans (mul_le_mul_of_nonneg_right (v.children hh hn g.ht g.hL s hB hf pr hp')
      (exp_pos _).le)
    rw [mul_assoc, ← exp_add] at hs
    have hA : 0 ≤ A := mul_nonneg (by positivity) (by linarith)
    refine combine u.saved_nonneg hbads hs ?_ (budget s.hx hw hB X _)
    exact add_nonneg (mul_nonneg (by positivity) (add_nonneg (by positivity) (by split <;> norm_num))) hA

end ProofComplexity.Records

