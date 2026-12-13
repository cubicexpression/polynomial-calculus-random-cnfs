module

public import ProofComplexity.Cut
public import ProofComplexity.Incidence

/-! Fresh indices at spaced cuts, round 13. All counts include the main row events. -/

@[expose] public section
namespace ProofComplexity.Cut
open Finset Real
open scoped Classical

variable {n k r P H t l d : ℕ}

/-- Keep a whole residue of cuts, preserving all their marks. Taking a
    best residue costs at most the factor 2P/H in the number of marks. -/
theorem thin_fresh {ι : Type} (M : Finset (Mark ι)) (hH : 0 < H) (hP : H ≤ P) :
    ∃ S : Finset (Mark ι), S ⊆ M ∧ M.card * H ≤ 2 * P * S.card ∧
      (∀ a ∈ S, ∀ b ∈ M, a.1 = b.1 → b ∈ S) ∧
      ∀ a ∈ S, ∀ b ∈ S, a.1 < b.1 → a.1*H + P ≤ b.1*H := by
  let m := P/H + 1
  have hm : 0 < m := Nat.succ_pos _
  have hlo : P ≤ m*H := by
    unfold m
    rw [Nat.add_mul, one_mul, Nat.mul_comm (P/H)]
    have := Nat.mod_add_div P H
    have := Nat.mod_lt P hH
    omega
  have hhi : m*H ≤ 2*P := by
    unfold m
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self P H
    omega
  let part (j : ℕ) := M.filter fun a => a.1 % m = j
  obtain ⟨j, _, hmax⟩ := exists_max_image (range m) (fun j => (part j).card)
    ⟨0, mem_range.mpr hm⟩
  refine ⟨part j, filter_subset _ _, ?_, ?_, ?_⟩
  · have hf : ∀ a ∈ M, a.1 % m ∈ range m := fun a _ => mem_range.mpr (Nat.mod_lt _ hm)
    have hc := sum_fiberwise_of_maps_to hf (fun _ => (1:ℕ))
    simp only [sum_const, smul_eq_mul, mul_one] at hc
    have he : M.card ≤ m * (part j).card := by
      rw [← hc]
      simpa only [sum_const, card_range, smul_eq_mul, part] using sum_le_sum hmax
    refine (Nat.mul_le_mul_right H he).trans ?_
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ hhi
  · intro a ha b hb he
    exact mem_filter.mpr ⟨hb, he ▸ (mem_filter.mp ha).2⟩
  · intro a ha b hb hlt
    have hmod := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    have hstep := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((Nat.modEq_iff_dvd' hlt.le).mp hmod)
    have := hlo.trans (Nat.mul_le_mul_right H hstep)
    rw [Nat.sub_mul] at this
    have := Nat.mul_le_mul_right H hlt.le
    omega

/-- The row may be marked many times. Its earliest marked cut must
    leave room for the gaps up to the last cut and the final reserve. -/
private theorem earliest {ι : Type} (M : Finset (Mark ι)) (hne : M.Nonempty)
    (tail : ∀ m ∈ M, m.1*H + 2*P ≤ t)
    (gap : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → a.1 ≤ b.1 → a.1*H + P ≤ b.1*H) :
    ∃ m ∈ M, m.1*H + (M.card+1)*P ≤ t := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    obtain ⟨m, hm, hmin⟩ := exists_min_image M Prod.fst hne
    refine ⟨m, hm, ?_⟩
    have hc := card_erase_add_one hm
    by_cases hs : (M.erase m).Nonempty
    · obtain ⟨a, ha, ht⟩ := ih _ (erase_ssubset hm) hs
        (fun x hx => tail _ (mem_erase.mp hx).2)
        (fun x hx y hy => gap _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2)
      obtain ⟨hne, ha⟩ := mem_erase.mp ha
      have hg := gap m hm a ha hne.symm (hmin _ ha)
      rw [hc] at ht
      rw [Nat.add_mul, one_mul]
      omega
    · rw [not_nonempty_iff_eq_empty.mp hs, card_empty] at hc
      simpa [← hc] using tail m hm

/-- Union over the k-r variables that have to land inside U. No
    independence of the variables of a single clause is assumed. -/
private theorem inside_count (U : Finset (Fin n)) (hr : r ≤ k) :
    ((univ.powersetCard k |>.filter (fun A : Finset (Fin n) => (A \ U).card ≤ r)).card : ℝ) ≤
      n.choose k * (k.choose r : ℝ) * ((U.card : ℝ)/n)^(k-r) := by
  let T := U.powersetCard (k-r)
  let C (S : Finset (Fin n)) := (univ.powersetCard k).filter (S ⊆ ·)
  have hs : ((univ.powersetCard k).filter fun A : Finset (Fin n) => (A \ U).card ≤ r) ⊆
      T.biUnion C := by
    intro A hA
    obtain ⟨ha, hu⟩ := mem_filter.mp hA
    have hcard := (mem_powersetCard.mp ha).2
    have := card_sdiff_add_card_inter A U
    obtain ⟨S, hS, he⟩ := exists_subset_card_eq (show k-r ≤ (A ∩ U).card by omega)
    exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨hS.trans inter_subset_right, he⟩,
      mem_filter.mpr ⟨ha, hS.trans inter_subset_left⟩⟩
  have hc (S) (hS : S ∈ T) : (C S).card = (n - (k-r)).choose (k-(k-r)) := by
    have he := (mem_powersetCard.mp hS).2
    unfold C
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega),
      he, card_univ, Fintype.card_fin]
  refine (Nat.cast_le.mpr ((card_le_card hs).trans (card_biUnion_le_card_mul _ _ _
    (fun S hS => (hc S hS).le)))).trans ?_
  have hU : U.card ≤ n := by simpa using card_le_card (subset_univ U)
  unfold T
  rw [card_powersetCard, Nat.cast_mul, ← Nat.cast_mul (n.choose k),
    ← Nat.choose_symm hr, Nat.choose_mul (Nat.sub_le k r), Nat.cast_mul,
    mul_right_comm (n.choose (k-r) : ℝ)]
  exact mul_le_mul_of_nonneg_right (choose_frac_le _ hU) (by positivity)

noncomputable def freshCost (k r : ℕ) : ℝ :=
  k.choose r * (2 * exp 1)^r / 2^k

private theorem shrink {x u : ℝ} (hr : r ≤ k) (hx : 0 ≤ x) (hu : 2*x + u ≤ 1) :
    x^(k-r) ≤ ((2 * exp 1)^r / 2^k) * exp (-(k:ℝ)*u) := by
  have h : x ≤ exp (-u)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    linarith [one_sub_le_exp_neg u]
  refine (pow_le_pow_left₀ hx h (k-r)).trans ?_
  rw [div_pow, mul_pow, div_mul_eq_mul_div, ← exp_nat_mul, ← exp_nat_mul,
    mul_assoc ((2:ℝ)^r), ← exp_add]
  have he : exp (((k-r:ℕ):ℝ) * -u) ≤ exp ((r:ℝ)*1 + -(k:ℝ)*u) := by
    rw [exp_le_exp, Nat.cast_sub hr]
    nlinarith [mul_le_mul_of_nonneg_left (show u ≤ 1 by linarith)
      (Nat.cast_nonneg (α := ℝ) r)]
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_right_comm ((2:ℝ)^r),
    ← pow_add, Nat.add_sub_of_le hr, mul_comm]
  exact mul_le_mul_of_nonneg_left he (by positivity)

private theorem single_fresh (U : Finset (Fin n)) (hn : 0 < n) (hr : r ≤ k)
    {u : ℕ} (hU : 2*U.card + u*P ≤ n) :
    (((univ.powersetCard k).filter (fun A : Finset (Fin n) => (A \ U).card ≤ r)).card : ℝ) ≤
      n.choose k * (freshCost k r * exp (-(k:ℝ)*(u*P/n))) := by
  have hu : 2 * ((U.card : ℝ)/n) + (u:ℝ)*P/n ≤ 1 := by
    rw [← mul_div_assoc, ← add_div, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hU
  refine (inside_count U hr).trans ((mul_le_mul_of_nonneg_left
    (shrink hr (by positivity) hu) (by positivity)).trans_eq ?_)
  unfold freshCost
  ring

variable {M : Finset (Mark (Row n k))} {V : Row n k → Finset (Fin n)}
  {e : Row n k → ℕ} {U : ℕ → Finset (Fin n)}

/-- Block numbers index the restart sets. Only marks of the same row need spacing. -/
structure Fresh (M : Finset (Mark (Row n k))) (V : Row n k → Finset (Fin n))
    (e : Row n k → ℕ) (U : ℕ → Finset (Fin n)) (d t l H P : ℕ) : Prop where
  free : ∀ m ∈ M, V m.2 = univ ∧ e m.2 = 0
  size : ∀ m ∈ M, (U m.1).card ≤ d + m.1*H + l
  tail : ∀ m ∈ M, m.1*H + 2*P ≤ t
  gap : ∀ a ∈ M, ∀ b ∈ M, a.2 = b.2 → a.1 < b.1 → a.1*H + P ≤ b.1*H
  half : 2*(d+t) ≤ n
  reserve : l ≤ P

private def fiber (M : Finset (Mark (Row n k))) (i : Row n k) :=
  M.filter (fun m => m.2 = i)

private noncomputable def price (M : Finset (Mark (Row n k))) (P r : ℕ) (i : Row n k) :=
  (if i ∈ M.image Prod.snd then freshCost k r else 1) *
    exp (-(k:ℝ)*((fiber M i).card*P/(n:ℝ)))

private theorem price_prod (M : Finset (Mark (Row n k))) (P r : ℕ) :
    ∏ i, price M P r i =
      freshCost k r ^ (M.image Prod.snd).card * exp (-(M.card:ℝ)*k*P/n) := by
  have hc : ∑ i, ((fiber M i).card : ℝ) = M.card := by
    simpa [fiber] using sum_fiberwise M Prod.snd (fun _ => (1:ℝ))
  unfold price
  rw [prod_mul_distrib, ← prod_filter, ← Real.exp_sum, ← mul_sum]
  simp only [div_eq_mul_inv, ← sum_mul, hc]
  simp only [filter_mem_eq_inter, univ_inter, prod_const]
  congr 2
  ring

private def pass (M : Finset (Mark (Row n k))) (U : ℕ → Finset (Fin n))
    (r : ℕ) (i : Row n k) (A : Finset (Fin n)) : Prop :=
  ∀ m ∈ fiber M i, (A \ U m.1).card ≤ r

private theorem Fresh.one_row (h : Fresh M V e U d t l H P)
    (hn : 0 < n) (hr : r ≤ k) (i : Row n k) :
    (∑ A ∈ (V i).powersetCard (k-e i), if pass M U r i A then (1:ℝ) else 0)
      ≤ (V i).card.choose (k-e i) * price M P r i := by
  by_cases hi : i ∈ M.image Prod.snd
  · have hf : (fiber M i).Nonempty := by
      obtain ⟨m, hm, he⟩ := mem_image.mp hi
      exact ⟨m, mem_filter.mpr ⟨hm, he⟩⟩
    obtain ⟨m, hm, ht⟩ := earliest (H := H) (P := P) (t := t) _ hf
      (fun a ha => h.tail _ (mem_filter.mp ha).1) (by
        intro a ha b hb hne hle
        obtain ⟨ha, ea⟩ := mem_filter.mp ha
        obtain ⟨hb, eb⟩ := mem_filter.mp hb
        exact h.gap _ ha _ hb (ea.trans eb.symm)
          (hle.lt_of_ne fun he => hne (Prod.ext he (ea.trans eb.symm))))
    have hsize : 2*(U m.1).card + (fiber M i).card*P ≤ n := by
      rw [Nat.add_mul, one_mul] at ht
      have := h.size _ (mem_filter.mp hm).1
      have := h.reserve
      have := h.half
      omega
    have hv := h.free _ (mem_filter.mp hm).1
    rw [(mem_filter.mp hm).2] at hv
    rw [hv.1, hv.2, Nat.sub_zero, card_univ, Fintype.card_fin, price, ite_eq_left hi, sum_boole]
    refine le_trans ?_ (single_fresh _ hn hr hsize)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro A ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2 m hm⟩
  · have he : fiber M i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro m hm
      exact hi (mem_image.mpr ⟨m, mem_filter.mp hm⟩)
    simp [pass, price, hi, he]

def accessible (M : Finset (Mark (Row n k))) (U : ℕ → Finset (Fin n)) (r : ℕ)
    (ω : Sample n k) : Prop :=
  ∀ m ∈ M, ((ω m.2).1.val \ U m.1).card ≤ r

noncomputable def freshTest (V Q : Row n k → Finset (Fin n)) (e : Row n k → ℕ)
    (M : Finset (Mark (Row n k))) (U : ℕ → Finset (Fin n)) (r : ℕ) :=
  (rowSamples V Q e).filter (accessible M U r)

/-- Joint count, valid also for a main description of probability zero.
    There is one exception cost per distinct index and one saving per mark. -/
theorem Fresh.conditional (h : Fresh M V e U d t l H P) (Q : Row n k → Finset (Fin n))
    (he : ∀ i, e i ≤ k) (hn : 0 < n) (hr : r ≤ k) :
    ((freshTest V Q e M U r).card : ℝ) ≤ (rowSamples V Q e).card *
      (freshCost k r ^ (M.image Prod.snd).card * exp (-(M.card:ℝ)*k*P/n)) := by
  let f (i : Row n k) (A : Finset (Fin n)) : ℝ := if pass M U r i A then 1 else 0
  have hsum : ((freshTest V Q e M U r).card : ℝ) ≤
      ∑ ω ∈ rowSamples V Q e, ∏ i, f i ((ω i).1.val ∩ V i) := by
    calc
      _ = ∑ _ω ∈ freshTest V Q e M U r, (1:ℝ) := by simp
      _ = ∑ ω ∈ freshTest V Q e M U r, ∏ i, f i ((ω i).1.val ∩ V i) := by
        refine sum_congr rfl fun ω hω => Eq.symm (prod_eq_one fun i _ => ?_)
        apply ite_eq_left
        intro m hm
        obtain ⟨hmem, rfl⟩ := mem_filter.mp hm
        rw [(h.free _ hmem).1, inter_univ]
        exact (mem_filter.mp hω).2 _ hmem
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ hw => (mem_filter.mp hw).1)
        (fun _ _ _ => prod_nonneg fun _ _ => by unfold f; split <;> norm_num)
  refine hsum.trans ?_
  unfold rowSamples
  rw [conditional_product _ _ _ he, ← rowSamples, rowSamples_card _ _ _ he,
    ← price_prod, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => by unfold f; split <;> norm_num)) ?_
  intro i _
  rw [mul_assoc (((Q i \ V i).card.choose (e i) : ℝ) * 2^k)]
  exact mul_le_mul_of_nonneg_left (h.one_row hn hr i) (by positivity)

/-- Lists of at most a changed coordinates, without order. -/
def changes (n a : ℕ) : Finset (Finset (Fin n)) :=
  (range (a+1)).biUnion fun i => univ.powersetCard i

theorem mem_changes {A : Finset (Fin n)} {a : ℕ} : A ∈ changes n a ↔ A.card ≤ a := by
  simp [changes, mem_powersetCard]

/-- For a prescribed set S of distinct fresh positions, record b cuts from J.
    Each selected cut specifies m of the positions, at most 4l old deletions
    and at most 5l additions. Different cuts can select the same position. -/
abbrev Payload (J : Finset ℕ) (S : Finset (Row n k)) (b m l : ℕ) :=
  Σ T : ↥(J.powersetCard b), ↥T.val →
    ↥(S.powersetCard m) × ↥(changes n (4*l)) × ↥(changes n (5*l))

theorem payload_count (J : Finset ℕ) (S : Finset (Row n k)) (b m l : ℕ) :
    Fintype.card (Payload J S b m l) ≤
      J.card.choose b * (S.card.choose m *
        ((∑ i ∈ range (4*l+1), n.choose i) * (∑ i ∈ range (5*l+1), n.choose i)))^b := by
  have h (a : ℕ) : (changes n a).card ≤ ∑ i ∈ range (a+1), n.choose i :=
    card_biUnion_le.trans_eq (by simp)
  unfold Payload
  rw [Fintype.card_sigma]
  refine le_trans (sum_le_sum (g := fun _ => (S.card.choose m *
    ((∑ i ∈ range (4*l+1), n.choose i) * (∑ i ∈ range (5*l+1), n.choose i)))^b) ?_) ?_
  · intro T _
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
      card_powersetCard, (mem_powersetCard.mp T.property).2]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul (h _) (h _))) b
  · simp only [sum_const, card_univ, Fintype.card_coe, card_powersetCard, smul_eq_mul, le_refl]

private theorem distinct_price {q : ℕ} (hq : 0 < q) (n k r : ℕ) :
    ((n*2^k).choose q : ℝ) * freshCost k r ^ q ≤
      (exp 1 * n / q * (k.choose r * (2 * exp 1)^r))^q := by
  refine (mul_le_mul_of_nonneg_right (choose_exp_le hq)
    (show 0 ≤ freshCost k r ^ q by unfold freshCost; positivity)).trans_eq ?_
  rw [← mul_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, freshCost]
  congr 1
  field_simp

/-- For a fixed main description, group marks by their distinct draw set.
    C counts the remaining choices per set, including the restart sets and
    the incidence of draws with cuts. Their events may overlap arbitrarily. -/
theorem fresh_family {ι : Type} {Y q C : ℕ}
    (F : Finset ι) (M : ι → Finset (Mark (Row n k))) (U : ι → ℕ → Finset (Fin n))
    (Q : Row n k → Finset (Fin n)) (he : ∀ i, e i ≤ k) (hn : 0 < n) (hr : r ≤ k)
    (hq : 0 < q) (valid : ∀ z ∈ F, Fresh (M z) V e (U z) d t l H P)
    (uses : ∀ z ∈ F, (M z).card = Y)
    (distinct : ∀ z ∈ F, ((M z).image Prod.snd).card = q)
    (cost : ∀ S : Finset (Row n k), S.card = q →
      (F.filter (fun z => (M z).image Prod.snd = S)).card ≤ C) :
    (((F.biUnion fun z => freshTest V Q e (M z) (U z) r).card : ℕ) : ℝ) ≤
      (rowSamples V Q e).card * C * (exp 1 * n / q * (k.choose r * (2 * exp 1)^r))^q *
        exp (-(Y:ℝ)*k*P/n) := by
  let I := (univ : Finset (Row n k)).powersetCard q
  have hf : ∀ z ∈ F, (M z).image Prod.snd ∈ I :=
    fun z hz => mem_powersetCard.mpr ⟨subset_univ _, distinct z hz⟩
  have hc : F.card ≤ (n*2^k).choose q * C := by
    have hsum := sum_fiberwise_of_maps_to hf (fun _ => (1:ℕ))
    simp only [sum_const, smul_eq_mul, mul_one] at hsum
    rw [← hsum]
    refine (sum_le_sum (s := I) (fun S hs => cost S (mem_powersetCard.mp hs).2)).trans_eq ?_
    simp [I, Row]
  let R := rowSamples V Q e
  let A := freshCost k r ^ q * exp (-(Y:ℝ)*k*P/n)
  have hA : 0 ≤ A := by unfold A freshCost; positivity
  calc
    _ ≤ ∑ z ∈ F, ((freshTest V Q e (M z) (U z) r).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _z ∈ F, R.card * A := by
      refine sum_le_sum fun z hz => ?_
      simpa only [uses z hz, distinct z hz, R, A] using (valid z hz).conditional Q he hn hr
    _ = F.card * (R.card * A) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (((n*2^k).choose q : ℝ) * C) * (R.card * A) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = R.card * (C : ℝ) * (((n*2^k).choose q : ℝ) * freshCost k r ^ q) *
        exp (-(Y:ℝ)*k*P/n) := by unfold A; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (distinct_price hq n k r) (by positivity)) (exp_pos _).le

end ProofComplexity.Cut
