module
public import ProofComplexity.Iteration
public import ProofComplexity.InitialCost

/-! Initial layer and absolute overhead in the Round 13 count.
    The layer retains witness compatibility separately from the iid row events. -/

@[expose] public section
namespace ProofComplexity
open Records Real Filter Finset Iteration
open scoped Classical

theorem initial_overhead {n k : ℕ} {C : ℝ} (hk : 0 < k) (hkn : 10*k ≤ n)
    (hz : 1000000000000 ≤ sqrt k) (hp : 30 ≤ log k) (hc : 0 < C) (hc' : C ≤ log k) :
    let d := ⌊claimCut C n k⌋₊
    let t := ⌊(n:ℝ)/2 - d⌋₊
    let h := ⌈(n:ℝ)/k⌉₊
    Records.exponent n k (witnessLimit n k) d t h ≤ entropyE C n k + 1135*((n:ℝ)/sqrt k) := by
  intro d t h
  obtain ⟨hx, _, hr, ht, _, _, _, _, _, _, hL⟩ :=
    ordered_parameters hk hkn hz hp hc.le (by linarith)
  have h0 : (n:ℝ)/2-d = (n:ℝ)/2 - ↑⌊claimCut C n k⌋ := by
    rw [← Int.natCast_floor_eq_floor hx, Int.cast_natCast]
  have h1 : (t:ℝ) = ↑⌊(n:ℝ)/2 - d⌋ := by
    rw [← Int.natCast_floor_eq_floor hr, Int.cast_natCast]
  have hb := batch_overhead hk (by omega) (by linarith) hc' h0 h1 (by positivity)
    (h := (h:ℝ)) rfl
  have h2 : (840*(witnessLimit n k:ℝ)+t)*log 2 ≤ 925*((n:ℝ)/sqrt k) := by
    have hle : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_left hle
      (show 0 ≤ 840*(witnessLimit n k:ℝ)+t by positivity)]
  unfold Records.exponent
  linarith only [hb, h2]


noncomputable def firstLayer (n k : ℕ) (C : ℝ) : Layer n k :=
  let d := ⌊claimCut C n k⌋₊
  let t := ⌊(n:ℝ)/2 - d⌋₊
  let h := ⌈(n:ℝ)/k⌉₊
  let L := witnessLimit n k
  let S := detailed n k L d t h
  let f := S.equivFin.symm
  {
    count := S.card
    V := fun j => (f j).val.1.1
    P := fun _ _ => univ
    e := fun j => (f j).val.1.2
    width := by
      intro j
      obtain ⟨_,_,_,_,_,_,r⟩ := mem_detailed.mp (f j).property
      exact r.count_le
    compatible := fun j ω => ∃ F ⊆ formula ω, L < F.card ∧ F.card ≤ 2*L ∧
      ¬ Removable F (f j).val.2 ∧
      ∃ idx pos a, Description ω F (f j).val.2 L t h idx pos a (f j).val.1.2 (f j).val.1.1
    weight := fun j => Records.weight k (f j).val.1.1
    nonneg := fun j => mul_nonneg (by positivity)
      (prod_nonneg fun _ _ => by positivity)
  }

theorem first_layer {n k : ℕ} {C B : ℝ} (hk : 0 < k) (hkn : 10*k ≤ n)
    (hz : 1000000000000 ≤ sqrt k) (hp : 30 ≤ log k) (hc : 0 < C) (hc' : C ≤ log k)
    (hB : 1135 ≤ B) :
    let D := firstLayer n k C
    (∀ ω, LeanMedium (formula ω) (witnessLimit n k) ⌊claimCut C n k⌋₊ → D.occurs ω) ∧
    (∑ j, D.weight j) ≤ size n k * exp (entropyE C n k + B * window n k) ∧
    (∀ j, D.mass j ≤ D.weight j * exp (B * window n k * log k)) := by
  let d := ⌊claimCut C n k⌋₊
  let t := ⌊(n:ℝ)/2 - d⌋₊
  let h := ⌈(n:ℝ)/k⌉₊
  let L := witnessLimit n k
  let S := detailed n k L d t h
  let f := S.equivFin.symm
  let D := firstLayer n k C
  have hn : 0 < n := by omega
  have hw : 0 ≤ window n k := by unfold window; positivity
  obtain ⟨_, hu, hr, _, ht, room, hh, _, _, _, hL⟩ :=
    ordered_parameters hk hkn hz hp hc.le (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro ω hw
    obtain ⟨F,hF,hl,hhi,T,hd,lean,idx,pos,a,e,V,r⟩ :=
      lean_medium_records hn hh ht room hw
    let u : ↥S := ⟨((V,e),T), mem_detailed.mpr ⟨ω,F,idx,pos,a,hd,r⟩⟩
    obtain ⟨j,hj⟩ := f.surjective u
    refine ⟨j, ?_, ?_⟩
    · change (∃ F ⊆ formula ω, L < F.card ∧ F.card ≤ 2*L ∧
        ¬ Removable F (f j).val.2 ∧
        ∃ idx pos a, Description ω F (f j).val.2 L t h idx pos a (f j).val.1.2 (f j).val.1.1)
      rw [hj]
      exact ⟨F,hF,hl,hhi,lean,idx,pos,a,r⟩
    · change ω ∈ rowSamples (f j).val.1.1 (fun _ => univ) (f j).val.1.2
      rw [hj]
      exact r.sample _ (fun _ _ => subset_univ _)
  · by_cases hS : S.Nonempty
    · obtain ⟨u,hu',hmax⟩ := exists_max_image S (fun u => Records.weight k u.1.1) hS
      obtain ⟨_,_,_,_,_,hd,r⟩ := mem_detailed.mp hu'
      have hsum := sum_le_card_nsmul univ D.weight (Records.weight k u.1.1)
        (fun j _ => hmax (f j).val (f j).property)
      rw [card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
      have hb := r.weighted hn hk hh hd (Int.natCast_floor_eq_floor hr) (Nat.le_ceil _)
        ((card_detailed hh (n := n) (k := k) (L := L) (d := d) (t := t)).trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))))
      refine (hsum.trans hb).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
      exact (initial_overhead hk hkn hz hp hc hc').trans
        (add_le_add_right (mul_le_mul_of_nonneg_right hB hw) _)
    · have hempty : (univ : Finset (Fin D.count)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j _
        exact hS ⟨_, (f j).property⟩
      rw [hempty, sum_empty]
      positivity
  · intro j
    obtain ⟨_,_,_,_,_,hd,r⟩ := mem_detailed.mp (f j).property
    refine (r.price hn hk (by omega) hh hd hu).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (D.nonneg j))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL
      (by norm_num : (0:ℝ) ≤ 840)) (by linarith : 0 ≤ log k+2)).trans ?_
    rw [mul_right_comm B, ← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hw
    linarith [mul_le_mul_of_nonneg_right hB (show 0 ≤ log k by linarith)]

end ProofComplexity
