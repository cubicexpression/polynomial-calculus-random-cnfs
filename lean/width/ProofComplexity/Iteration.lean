module

public import ProofComplexity.Entropy

/-! A conditional multiscale count. Indices decrease as the construction runs.
    Layer d precedes the first test, layer 0 is the final description family. -/

@[expose] public section
namespace ProofComplexity
open Finset Filter Real
open scoped Classical

universe u
variable {n k d : ℕ} {B A X Y C : ℝ}

namespace Iteration

/-- The weight at a node is its counting bound before charging the current
    active pools. A compatible occurrence must also satisfy the row description. -/
structure Layer (n k : ℕ) where
  count : ℕ
  V : Fin count → Fin (n*2^k) → Finset (Fin n)
  P : Fin count → Fin (n*2^k) → Finset (Fin n)
  e : Fin count → Fin (n*2^k) → ℕ
  width : ∀ j i, e j i ≤ k
  compatible : Fin count → Sample n k → Prop
  weight : Fin count → ℝ
  nonneg : ∀ j, 0 ≤ weight j

def Layer.occurs (L : Layer n k) (ω : Sample n k) : Prop :=
  ∃ j, L.compatible j ω ∧ ω ∈ rowSamples (L.V j) (L.P j) (L.e j)

noncomputable def Layer.mass (L : Layer n k) (j : Fin L.count) : ℝ :=
  (rowSamples (L.V j) (L.P j) (L.e j)).card

noncomputable def scale (Y : ℝ) (i : ℕ) := Y * 2^i

/-- The first step is allowed a separate constant overhead. -/
noncomputable def charge (Y : ℝ) (d i : ℕ) : ℝ :=
  log (scale Y i)^2 / (scale Y i)^2 + if i+1 = d then 1 else 0

noncomputable abbrev window (n k : ℕ) : ℝ := (n : ℝ) / sqrt k
noncomputable abbrev size (n k : ℕ) : ℝ := Fintype.card (Sample n k)

/-- Local input still required from the combinatorial construction. Test failures
    are counted under the original law, and child events need not be nested. -/
structure Steps (B A C Y : ℝ) (n k d : ℕ) where
  L : ℕ → Layer n k
  parent : ∀ i, Fin (L i).count → Fin (L (i+1)).count
  bad : ℕ → Fin 3 → Finset (Sample n k)
  depth : 0 < d ∧ d ≤ n
  first : scale Y (d-1) = log k
  start : ∀ ω, LeanMedium (formula ω) (witnessLimit n k) ⌊claimCut C n k⌋₊ →
    (L d).occurs ω
  step : ∀ i < d, ∀ ω, (L (i+1)).occurs ω →
    (∃ c, ω ∈ bad i c) ∨ (L i).occurs ω
  base : (∑ j, (L d).weight j) ≤ size n k * exp (entropyE C n k + B * window n k)
  children : ∀ i < d, ∀ j,
    (∑ r with parent i r = j, (L i).weight r) ≤
      (L (i+1)).weight j * exp (B * window n k * charge Y d i)
  active : ∀ i ≤ d, ∀ j, (L i).mass j ≤
    (L i).weight j * exp (B * window n k * scale Y (i-1))
  test : ∀ i < d, (∑ j, (L (i+1)).mass j) ≤ size n k * exp (A * window n k * scale Y i) →
    ∀ c, ((bad i c).card : ℝ) ≤ size n k * exp (-window n k)

theorem charges (hy : 1 ≤ Y) (d : ℕ) : (∑ i ∈ range d, charge Y d i) ≤ 9 := by
  simp only [charge, scale, sum_add_distrib]
  have h := (retirement_sum Y hy d).trans
    (div_le_self (by norm_num : (0:ℝ) ≤ 8) hy)
  have h1 : (∑ i ∈ range d, if i+1 = d then (1:ℝ) else 0) ≤ 1 := by
    cases d with
    | zero => simp
    | succ d => simp
  exact (add_le_add h h1).trans (by norm_num)

theorem Steps.weights (S : Steps B A C Y n k d) (hB : 0 ≤ B) (hy : 1 ≤ Y)
    (i : ℕ) (hi : i ≤ d) :
    (∑ j, (S.L i).weight j) ≤ size n k * exp (entropyE C n k + 10 * B * window n k) := by
  have hw : 0 ≤ B * window n k := by unfold window; positivity
  let cost (i : ℕ) := ∑ r ∈ range i, charge Y d r
  have h : (∑ j, (S.L i).weight j) ≤ size n k *
      exp (entropyE C n k + B * window n k * (1 + cost d - cost i)) := by
    induction hi using Nat.decreasingInduction with
    | self => simpa using S.base
    | of_succ i hi ih =>
      rw [← sum_fiberwise univ (S.parent i)]
      refine (sum_le_sum (fun j _ => S.children i hi j)).trans ?_
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans_eq ?_
      have he : cost (i+1) = cost i + charge Y d i := sum_range_succ _ _
      rw [mul_assoc, ← exp_add, he]
      congr 2
      ring
  have hn : 0 ≤ cost i := sum_nonneg fun _ _ => by
    unfold charge
    split <;> positivity
  have hc : 1 + cost d - cost i ≤ 10 := by
    have : cost d ≤ 9 := charges hy d
    linarith
  exact h.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hc hw])) (by unfold size; positivity))

theorem Steps.mass_bound (S : Steps B A C Y n k d) (hB : 0 ≤ B) (hy : 1 ≤ Y)
    (i : ℕ) (hi : i ≤ d) :
    (∑ j, (S.L i).mass j) ≤ size n k * exp
      (entropyE C n k + 10 * B * window n k + B * window n k * scale Y (i-1)) := by
  rw [exp_add, ← mul_assoc]
  refine (sum_le_sum (fun j _ => S.active i hi j)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (S.weights hB hy i hi) (exp_pos _).le

/-- The pre-test constant does not depend on the terminal scale. -/
theorem Steps.test_bound (S : Steps B (11*B+1) C Y n k d)
    (hB : 0 ≤ B) (hy : 1 ≤ Y) (hc : 0 < C) (hn : 0 < n) (hk : 0 < k)
    (i : ℕ) (hi : i < d) :
    ((univ.biUnion (S.bad i)).card : ℝ) ≤ size n k * (3 * exp (-window n k)) := by
  have he : entropyE C n k ≤ 0 := by
    refine (entropyE_le hc hn hk).trans ?_
    rw [neg_mul, neg_mul, neg_mul]
    exact (sub_le_self _ (by positivity)).trans (neg_nonpos.mpr (by positivity))
  have htest := S.test i hi (by
    refine (S.mass_bound hB hy (i+1) hi).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by unfold size; positivity))
    have hx : 1 ≤ scale Y i := one_le_mul_of_one_le_of_one_le hy (one_le_pow₀ (by norm_num))
    have hw : 0 ≤ window n k := by unfold window; positivity
    simp only [Nat.add_sub_cancel]
    linarith [mul_le_mul_of_nonneg_left hx (mul_nonneg hB hw),
      mul_nonneg hw (show 0 ≤ scale Y i by linarith)])
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun c _ => htest c)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring


/-- Either one of the tests failed, or some terminal row description covers
    the sample. Compatibility is used only for propagation along the levels. -/
theorem Steps.cover (S : Steps B (11*B+1) C Y n k d)
    (hB : 0 ≤ B) (hx : 1 ≤ X) (hy : X ≤ Y) (hy' : Y < 2*X)
    (hc : 0 < C) (hn : 0 < n) (hk : 0 < k) :
    EntropyCover C (10*B + 2*B*X) n k := by
  let tests (i : Fin n) := if i.val < d then univ.biUnion (S.bad i.val) else ∅
  let L := S.L 0
  refine ⟨L.count, L.V, L.P, L.e, tests, L.width, ?_, ?_, ?_⟩
  · intro ω hω
    by_cases h : ∃ i, ω ∈ tests i
    · exact Or.inl h
    have h0 : L.occurs ω := by
      refine Nat.decreasingInduction (motive := fun i _ => (S.L i).occurs ω)
        ?_ (S.start ω hω) (Nat.zero_le d)
      intro i hi ih
      rcases S.step i hi ω ih with ⟨c, hbad⟩ | hnext
      · apply False.elim
        apply h
        refine ⟨⟨i, hi.trans_le S.depth.2⟩, ?_⟩
        simp only [tests, ite_eq_left hi]
        exact mem_biUnion.mpr ⟨c, mem_univ _, hbad⟩
      · exact hnext
    obtain ⟨j, _, hj⟩ := h0
    exact Or.inr ⟨j, hj⟩
  · intro i
    unfold tests
    split
    next hi => exact S.test_bound hB (hx.trans hy) hc hn hk _ hi
    next => simp only [card_empty, Nat.cast_zero]; positivity
  · have hsum : (∑ j, L.mass j) ≤ size n k * exp
        (entropyE C n k + (10*B + 2*B*X) * window n k) := by
      refine (S.mass_bound hB (hx.trans hy) 0 (Nat.zero_le d)).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by unfold size; positivity))
      simp only [scale, Nat.zero_sub, pow_zero, mul_one]
      have hw : 0 ≤ B * window n k := by unfold window; positivity
      linarith [mul_le_mul_of_nonneg_left hy'.le hw]
    exact (sum_congr rfl (fun j _ => (rowSamples_card (L.V j) (L.P j) (L.e j)
      (L.width j)).symm)).le.trans hsum

end Iteration

/-- External hypothesis. One absolute price bound B must work before selecting
    the test constant A, and the minimum scale X cannot depend on C or w. -/
def UniformIteration : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ A : ℝ, 0 < A → ∃ X : ℝ, 1 ≤ X ∧
    ∀ C : ℝ, 0 < C → ∀ w : ℕ → ℕ, GrowingWidth w →
    ∀ᶠ n in atTop, ∃ Y : ℝ, X ≤ Y ∧ Y < 2*X ∧
      ∃ d, Nonempty (Iteration.Steps B A C Y n (w n) d)

theorem cover_of_iteration (h : UniformIteration) : UniformEntropyCover := by
  obtain ⟨B, hB, iter⟩ := h
  obtain ⟨X, hx, hX⟩ := iter (11*B+1) (by positivity)
  refine ⟨10*B + 2*B*X, by positivity, ?_⟩
  intro C hc w hw
  filter_upwards [hX C hc w hw, hw.eventually_valid] with n hn hk
  obtain ⟨Y, hy, hy', d, ⟨S⟩⟩ := hn
  exact S.cover hB hx hy hy' hc (hk.1.trans_le hk.2) hk.1

theorem round13_of_iteration (h : UniformIteration) : Round13.{u} :=
  round13_of_cover (cover_of_iteration h)

end ProofComplexity
