module
public import ProofComplexity.FarEvent
public import ProofComplexity.FreshEncode
public import ProofComplexity.Near
public import ProofComplexity.Tree

/-! The three classes of successful cuts cover all compatible witnesses, Round 13 §5. -/

@[expose] public section
namespace ProofComplexity.Records.Entry
open Finset Real
open scoped Classical

variable {n k L d t h H P G l b : ℕ} {x W : ℝ} {u : Entry n k}
    {ω : Sample n k} {B : Finset (Clause (Fin n))} {idx : ℕ → Index n k}
    {pos : ℕ → Fin n} {a : Index n k → ℕ}

def nearAt (u : Entry n k) (t H G l b : ℕ) (x : ℝ) (ω : Sample n k) : Prop :=
  ∃ S ⊆ u.nearRows t H G b, S.card = (l+2)/3 ∧
    ∃ O ⊆ u.nearVars H b, O.card = 3*l ∧
      ∀ j ∈ S, (((ω j).1.val ∩ O).card : ℝ) ≤ 70*log x

theorem lengths (s : ScaleBounds n k h l H P x W) (hG : G = 2*h*⌈x^10/2⌉₊) :
    h ≤ l ∧ l ≤ G ∧ h*x^10 ≤ (G:ℝ) ∧ (G:ℝ) ≤ 3*l*x^4 := by
  have hx : 1 ≤ x := by linarith [s.hx]
  have hpow : 2 ≤ x^4 := by
    linarith [s.hx, pow_le_pow_right₀ hx (show 1 ≤ 4 by decide)]
  have h10 : 1 ≤ x^10 := one_le_pow₀ hx
  have hll : (h:ℝ)*x^6 ≤ l := by
    rw [s.hl, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have hlu : (l:ℝ) ≤ 2*h*x^6 := by
    rw [s.hl, Nat.cast_mul]
    have hc : (⌈x^6⌉₊:ℝ) ≤ 2*x^6 := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ x^6), one_le_pow₀ (n := 6) hx]
    linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) h)]
  have hgl : h*x^10 ≤ (G:ℝ) := by
    rw [hG, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_left (Nat.le_ceil (x^10/2)) (Nat.cast_nonneg (α := ℝ) h)]
  have hgu : (G:ℝ) ≤ 3*h*x^10 := by
    rw [hG, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hc : (⌈x^10/2⌉₊:ℝ) ≤ 3*x^10/2 := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ x^10/2)]
    linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) h)]
  refine ⟨?_, ?_, hgl, ?_⟩
  · exact_mod_cast ((le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) h)
      (one_le_pow₀ hx)).trans hll)
  · have hl : (l:ℝ) ≤ G := by
      linarith only [hlu, hgl, mul_le_mul_of_nonneg_left hpow (show 0 ≤ (h:ℝ)*x^6 by positivity)]
    exact_mod_cast hl
  · linarith only [hgu, mul_le_mul_of_nonneg_right hll (show 0 ≤ x^4 by positivity)]

/-- Every success of an actual witness yields at least one test, stated using
    data recovered from the recorded entry. -/
theorem trichotomy (v : u.Valid L d t h) (g : Regime n k L d t h W)
    (s : ScaleBounds n k h l H P x W) (hx : 1000 ≤ x) (hG : G = 2*h*⌈x^10/2⌉₊)
    (r : Description ω B u.T L t h idx pos a u.e u.V)
    (hF : B ⊆ formula ω) (hB : B.card ≤ 2*L) (lean : ¬ Removable B u.T)
    (hcut : b ∈ successes ω B u.T idx pos u.A t H P l) :
    u.freshAt d t H l ω b ∨ u.farAt t h H G l b ω ∨ u.nearAt t H G l b x ω := by
  obtain ⟨hh,hn⟩ := g.pos
  have hd := (v.rows hh hn).1
  have hnt : u.T.card + t < n := by omega
  have hx' : 0 < x := by linarith
  have hH : 0 < H := by rw [s.hH]; positivity
  have align : h ∣ H := by rw [s.hH]; simp
  obtain ⟨hl, hlg, hlo, hhi⟩ := lengths s hG
  have hL : 2*L ≤ G*k^2 := g.room.trans (Nat.mul_le_mul_right _ (hl.trans hlg))
  obtain ⟨hb, hv, S, hs, Y, hsize, hy, sw⟩ := mem_filter.mp hcut
  have hi := (Nat.le_add_right _ _).trans (cut_end hH hb)
  obtain ⟨A, ha, he, inj⟩ := r.representatives hF
  have hA : A.card ≤ 2*L := by rw [← card_image_of_injOn inj, he]; exact hB
  obtain ⟨U, _, hu, hadd, hdel, ho, D, hD, hdc, hcost⟩ :=
    r.restart lean ha he inj hi hv.le (hs.trans inter_subset_right) hsize hy sw
  have rows := r.recover_rows hh hnt le_rfl (.inl rfl)
  have vars := r.recover_vars hh hnt hi (.inr (align.trans (Nat.dvd_mul_left H b)))
  let J := A \ pref idx (b*H)
  let M := pref idx t
  let w (j) := ((ω j).1.val \ U).card
  by_cases hf : (l+3)/4 ≤ (accessibleFresh J M w).card
  · left
    have hf' : ⌈(l:ℝ)/4⌉₊ ≤ (accessibleFresh J M w).card := by
      rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
      exact_mod_cast (show l ≤ (accessibleFresh J M w).card*4 by omega)
    obtain ⟨I, hI, hi⟩ := exists_subset_card_eq hf'
    rw [freshAt, rows, vars, ← hd]
    refine ⟨U, hu, hdel, hadd, I, hi, ?_⟩
    intro j hj
    obtain ⟨hj, hw⟩ := mem_filter.mp (hI hj)
    exact ⟨(mem_sdiff.mp hj).2, hw⟩
  right
  let Q := accessibleDistant J M a w (b*H) G h
  by_cases hq : (l+3)/4 ≤ Q.card
  · left
    let E := M.filter fun j => k < 2*u.e j
    have hc : 20*E.card ≤ l := r.few_heavy hx s.hp hL hhi
    have ht : (l+4)/5 ≤ (Q \ E).card := by
      have := card_le_card_sdiff_add_card (s := Q) (t := E)
      omega
    obtain ⟨I, hI, hi⟩ := exists_subset_card_eq ht
    rw [farAt, rows, vars]
    let Z := u.T ∪ pref pos (b*H)
    refine ⟨U \ Z, hadd, I, by omega, by omega, ?_⟩
    intro j hj
    obtain ⟨hj, hn⟩ := mem_sdiff.mp (hI hj)
    obtain ⟨hm, hfar, hw⟩ := mem_filter.mp hj
    have hj' := (mem_inter.mp hm).2
    have hgj := hh.trans_le (hl.trans hlg)
    simp only [endpoint, r.recover_endpoint hh hj']
    refine ⟨hj', le_of_not_gt fun h => hn (mem_filter.mpr ⟨hj',h⟩), by omega, ?_⟩
    refine le_trans (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff (Subset.refl _) ?_))) hw
    intro y hy
    by_cases hz : y ∈ Z
    · exact mem_union_left _ hz
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hy,hz⟩)
  right
  obtain ⟨I, _, hi, hI⟩ := r.remaining w hh hl hlg hx s.hp hL hlo hhi hA hD hdc hcost
    (lt_of_not_ge hf) (lt_of_not_ge hq)
  exact near_mark r hh hnt hH align hb hI hi ho

/-- An excessive number of successful cuts gives one of the three exceptional
    events. The three classes need not be disjoint. -/
theorem classify (v : u.Valid L d t h) (g : Regime n k L d t h W)
    (s : ScaleBounds n k h l H P x W) (hx : 1000 ≤ x) (hG : G = 2*h*⌈x^10/2⌉₊) :
    u.excess L t h l H P W x ⊆
      (rowSamples u.V u.pool u.e).filter (u.manyFresh d t H P l W x) ∪
        u.farBad t h H P l G W x ∪ u.nearBad t H P l G W x := by
  intro ω hω
  obtain ⟨hs, B, idx, pos, ⟨hF, _, hB, lean, a, r⟩, hex⟩ := mem_filter.mp hω
  let I := successes ω B u.T idx pos u.A t H P l
  let F := I.filter (u.freshAt d t H l ω)
  let Q := I.filter fun b => u.farAt t h H G l b ω
  let N := I.filter fun b => u.nearAt t H G l b x ω
  have hi : I ⊆ cuts t H P := filter_subset _ _
  have hsub : I ⊆ F ∪ Q ∪ N := by
    intro b hb
    rcases trichotomy v g s hx hG r hF hB lean hb with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hb,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hb,h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,h⟩)
  by_cases hf : W ≤ (F.card:ℝ)*l*x^4
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨hs, F, (filter_subset _ _).trans hi, hf, fun _ h => (mem_filter.mp h).2⟩))
  by_cases hq : W ≤ (Q.card:ℝ)*l*x^4
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
      ⟨hs, Q, (filter_subset _ _).trans hi, hq, fun _ h => (mem_filter.mp h).2⟩))
  have hn : W ≤ (N.card:ℝ)*l*x^4 := by
    have hcard : I.card ≤ F.card + Q.card + N.card := (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have hle : (I.card:ℝ) ≤ F.card + Q.card + (N.card:ℝ) := by exact_mod_cast hcard
    have hw := (Nat.cast_nonneg (α := ℝ) t).trans g.ht
    change 4*W < (I.card:ℝ)*l*x^4 at hex
    linarith only [hex, hw, hf, hq,
      mul_le_mul_of_nonneg_right hle (show 0 ≤ (l:ℝ)*x^4 by positivity)]
  exact mem_union_right _ (mem_filter.mpr
    ⟨hs, N, (filter_subset _ _).trans hi, hn, fun _ h => (mem_filter.mp h).2⟩)

end ProofComplexity.Records.Entry
