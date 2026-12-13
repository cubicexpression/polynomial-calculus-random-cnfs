module
public import ProofComplexity.FarSaving
public import ProofComplexity.FarCode
public import ProofComplexity.Tree

/-! Union bound over the full family of distant tests under the original row law. -/
@[expose] public section
namespace ProofComplexity.Records.Entry
open Finset Real Cut
open scoped Classical

variable {n k h t d L H P l G : ℕ} {W x A : ℝ} {u : Entry n k}

private noncomputable def lowHits (u : Entry n k) (C : Index n k → Finset (Fin n)) (z : ℝ) :=
  let μ := ∑ i, (↑(k-u.e i : ℕ):ℝ)*((C i).card/((u.V i).card:ℝ))
  if ∀ i, C i ⊆ u.V i then
    (rowSamples u.V u.pool u.e).filter fun ω =>
      hitTotal u.V C ω - (1-exp (-1))*μ ≤ z
  else ∅

private theorem low_card (he : ∀ i, u.e i ≤ k) (hv : ∀ i, 0 < (u.V i).card)
    (C : Index n k → Finset (Fin n)) (z : ℝ) :
    ((lowHits u C z).card:ℝ) ≤ (rowSamples u.V u.pool u.e).card * exp z := by
  let μ := ∑ i, (↑(k-u.e i : ℕ):ℝ)*((C i).card/((u.V i).card:ℝ))
  unfold lowHits
  dsimp only
  split
  next hc =>
    simp only [sub_le_iff_le_add]
    simpa only [μ,add_sub_cancel_right] using conditional_hits u.V u.pool C u.e he hc hv
      (z+(1-exp (-1))*μ)
  next => rw [card_empty, Nat.cast_zero]; positivity

theorem Valid.far_bound (v : u.Valid L d t h) (g : Regime n k L d t h W)
    (s : ScaleBounds n k h l H P x W) (ha : 0 < A) (hx : 100000*(A+1000) ≤ x)
    (hl : 0 < l) (hlH : l ≤ H) (hg : H ≤ G) (hG : 12*h+30*l ≤ G)
    (hG' : (h:ℝ)*x^10 ≤ G) :
    ((u.farBad t h H P l G W x).card:ℝ) ≤
      (rowSamples u.V u.pool u.e).card * exp (-A*W*x-W) := by
  obtain ⟨hh,hn⟩ := g.pos
  obtain ⟨hd,_,_,_,hv,he⟩ := v.rows hh hn
  have hv' := fun j => g.hd.trans_le (hv j)
  have hn' : u.T.card+t<n := by omega
  have hk0 := g.hk
  have hn0 := hk0.trans_le g.hn
  have hw : 0 < W := by rw [g.hw]; positivity
  have hk : n ≤ h*k := by
    exact_mod_cast (div_le_iff₀ (by positivity : (0:ℝ)<k)).mp
      (show (n:ℝ)/k ≤ h by rw [s.hh]; exact Nat.le_ceil _)
  have hH : (h:ℝ)*x^8 ≤ H := by
    rw [s.hH, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have align : h ∣ H := by rw [s.hH]; simp
  obtain ⟨w,F,idx,pos,a,_,r⟩ := mem_detailed.mp v.1
  change Description w F u.T L t h idx pos a u.e u.V at r
  let plans := books idx pos t H P l G W
  let event := fun f : Book n k t => lowHits u (u.decodeFar h H P G pos f) (-A*W*x-100*W)
  have cover : u.farBad t h H P l G W x ⊆ plans.biUnion event := by
    intro ω hω
    obtain ⟨q,R,Y,big,kept,z,hy,hits⟩ := far_marks (hl.trans_le hlH) hg hω
    obtain ⟨good,size⟩ := z.geometry r hn' hh (hl.trans_le hlH) align hg hG hy
    obtain ⟨f,hf,eq⟩ := z.encode r hn' hh (hl.trans_le hlH) align hg hy g.ht
    refine mem_biUnion.mpr ⟨f,hf,?_⟩
    unfold event
    rw [eq]
    simp only [lowHits,ite_eq_left good.test_subset]
    refine mem_filter.mpr ⟨(mem_filter.mp hω).1, ?_⟩
    refine good.far_saving ?_ hv' hh hn0 hk hH size ?_ kept big hw ha hx hits
    · intro m hm
      obtain ⟨hj,light⟩ := z.main m hm
      rw [r.recover_rows hh hn' le_rfl (.inl rfl)] at hj
      have hb := r.endpoint_bounds hh hj
      rw [hb.2.2,hd]
      exact ⟨light,(Nat.mul_le_mul_left _ (Nat.add_le_add_left hb.1 _)).trans g.half⟩
    · intro m _
      exact hG'.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by positivity)))
  refine (Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul plans _ _ (fun f _ => low_card he hv' (u.decodeFar h H P G pos f)
    (-A*W*x-100*W))).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (books_card hl hlH hg g.ht) (by positivity)).trans ?_
  rw [mul_left_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

end ProofComplexity.Records.Entry
