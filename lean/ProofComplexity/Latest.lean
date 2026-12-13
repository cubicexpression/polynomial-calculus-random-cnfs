module
public import ProofComplexity.Transition
public import ProofComplexity.ScaleCharges
public import ProofComplexity.InitialCost

/-! Costs in the multiscale argument. Each row has exactly one current pool. -/
@[expose] public section
namespace ProofComplexity.Records
open Finset Real
open scoped Classical

variable {n k h t d L l H P : ℕ} {B x W y : ℝ} {u : Entry n k}
    {first : Prop} [Decidable first]

noncomputable def Entry.factor (u : Entry n k) (j : Index n k) : ℝ :=
  (max 1 (3*(k:ℝ)*(u.pool j \ u.V j).card/n))^(u.e j)

noncomputable def Entry.saved (u : Entry n k) : ℝ :=
  weight k u.V * ∏ j ∈ univ \ u.A, u.factor j

theorem Entry.saved_nonneg (u : Entry n k) : 0 ≤ u.saved := by
  unfold saved factor weight
  exact mul_nonneg (mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity))
    (prod_nonneg fun _ _ => by positivity)

theorem Entry.Valid.rows (v : u.Valid L d t h) (hh : 0 < h) (hn : d+t < n) :
    u.T.card = d ∧ u.A.card ≤ t ∧ (∑ i ∈ u.A, u.e i) ≤ 840*L ∧
    (∑ i ∈ u.A, (7/6:ℝ)^(u.e i)) ≤ 200*L ∧ (∀ j, d ≤ (u.V j).card) ∧ (∀ j, u.e j ≤ k) := by
  obtain ⟨ω,F,idx,pos,a,hd,r⟩ := mem_detailed.mp v.1
  change Description ω F u.T L t h idx pos a u.e u.V at r
  have ha : u.A ⊆ pref idx t := v.2.trans_eq (r.recover_rows hh (hd ▸ hn) le_rfl (.inl rfl))
  refine ⟨hd,(card_le_card ha).trans_eq (pref_card r.distinct le_rfl),
    (sum_le_sum_of_subset ha).trans r.linear,
    (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => by positivity)).trans r.exponential,
    ?_, r.count_le⟩
  intro j
  by_cases hj : j ∈ pref idx t
  · rw [(r.endpoint_bounds hh hj).2.2, hd]
    omega
  · rw [r.unused _ hj, card_univ, Fintype.card_fin]
    omega

def Entry.priced (u : Entry n k) (y : ℝ) :=
  ∀ j ∈ u.A, 3*(k:ℝ)*(u.pool j).card/n ≤ y

private theorem Entry.priced.prod (pr : u.priced y) (hy : 1 ≤ y)
    {R : Finset (Index n k)} (hr : R ⊆ u.A) {q : ℝ} (hq : (∑ i ∈ R, (u.e i : ℝ)) ≤ q) :
    ∏ i ∈ R, u.factor i ≤ exp (q * log y) := by
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hq (log_nonneg hy)))
  rw [sum_mul, exp_sum]
  refine prod_le_prod₀ (fun i _ => by unfold factor; positivity) fun i hi => ?_
  rw [factor, exp_nat_mul, exp_log (by linarith)]
  refine pow_le_pow_left₀ (by positivity) (max_le hy (le_trans ?_ (pr i (hr hi)))) _
  have h := card_le_card (sdiff_subset (s := u.pool i) (t := u.V i))
  gcongr

theorem Entry.Valid.mass (v : u.Valid L d t h) (hh : 0 < h) (hn : d+t < n)
    (hu : n^2 ≤ 3*d*(n-k)) (hL : (L : ℝ) ≤ 11/10*W)
    (s : ScaleBounds n k h l H P x W) (hB : 1000000 ≤ B) (hf : first → x = log k)
    (pr : u.priced (scalePrice k x first)) :
    ((rowSamples u.V u.pool u.e).card : ℝ) ≤ u.saved * exp (B*W*x) := by
  obtain ⟨_,_,hs,_,hv,he⟩ := v.rows hh hn
  refine (rowSamples_price _ _ _ (s.hk.trans_le s.hn) s.hn he
    (fun i => hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hv i))))).trans ?_
  change weight k u.V * (∏ i, u.factor i) ≤ _
  rw [← prod_sdiff (subset_univ u.A), ← mul_assoc]
  have ha : (∑ i ∈ u.A, (u.e i:ℝ)) ≤ 924*W := by
    rw [← Nat.cast_sum]
    refine (Nat.cast_le.mpr hs).trans ?_
    rw [Nat.cast_mul]
    norm_num
    linarith only [hL]
  exact mul_le_mul_of_nonneg_left ((pr.prod (s.price_one first) (Subset.refl _) ha).trans
    (exp_le_exp.mpr (s.active hB hf))) u.saved_nonneg

theorem Entry.Valid.children (v : u.Valid L d t h) (hh : 0 < h) (hn : d+t < n)
    (ht : (t:ℝ) ≤ W) (hL : (L : ℝ) ≤ 11/10*W) (s : ScaleBounds n k h l H P x W)
    (hB : 1000000 ≤ B) (hf : first → x = log k)
    (pr : u.priced (scalePrice k x first))
    (hp : ∀ b ∈ cuts t H P, ((u.available H b).card : ℝ) ≤ scalePrice k x first*l) :
    (∑ c ∈ u.options t H P l W x, (u.child c).saved) ≤
      u.saved * exp (B*W*((log x)^2/x^2 + if first then 1 else 0)) := by
  let y := scalePrice k x first
  let Z := u.options t H P l W x
  let R := (1820*W*log x/x^2)*log y
  obtain ⟨_,ha,_,he,_,_⟩ := v.rows hh hn
  have he' : (∑ i ∈ u.A, (7/6:ℝ)^(u.e i)) ≤ 220*W := by linarith
  have hc (c : Choice n k t H P) (hc : c ∈ Z) :
      (u.child c).saved ≤ u.saved * exp R := by
    obtain ⟨hr,hq⟩ := mem_filter.mp (mem_product.mp hc).1
    have hsub := mem_powerset.mp hr
    have heq : univ \ (u.child c).A = (univ \ u.A) ∪ c.1 := by
      change univ \ (u.A \ c.1) = _
      ext; simp; tauto
    have heq' : (u.child c).saved = u.saved * ∏ j ∈ c.1, u.factor j := by
      unfold saved
      rw [mul_assoc, ← prod_union (Disjoint.mono_right hsub sdiff_disjoint), ← heq]
      congr 1
      apply prod_congr rfl
      intro j hj
      have hnj : j ∉ u.A \ c.1 := (mem_sdiff.mp hj).2
      simp only [factor, Entry.child, ite_eq_right hnj]
    rw [heq']
    exact mul_le_mul_of_nonneg_left (pr.prod (s.price_one first) hsub
      (retirement_exceptions _ s.hx hsub hq he')) u.saved_nonneg
  have hcount := Entry.options_card s.hx (s.price_one first) ((Nat.cast_le.mpr ha).trans ht) hp
  refine (sum_le_card_nsmul Z _ _ hc).trans ?_
  rw [nsmul_eq_mul, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ u.saved_nonneg
  refine (mul_le_mul_of_nonneg_right hcount (exp_pos _).le).trans ?_
  rw [← exp_add, ← mul_assoc (↑(t/H:ℕ):ℝ)]
  exact exp_le_exp.mpr (s.charge ht hB hf)

end ProofComplexity.Records
