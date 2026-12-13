module

public import ProofComplexity.Moment

/-! Cut geometry and the shared-draw incidence test of rounds 12 and 13. -/

@[expose] public section
namespace ProofComplexity.Cut
open Finset Real

variable {ι : Type} {n k H h G B t l : ℕ}

/-- A mark is a block number and an indexed draw. Its cut is at position i*H. -/
abbrev Mark (ι : Type) := ℕ × ι

/-- Ceiling of 3B/H for positive H and B. -/
def period (B H : ℕ) := (3*B-1)/H + 1

theorem period_bounds (hH : 0 < H) (hB : H ≤ B) :
    3*B ≤ period B H * H ∧ period B H * H ≤ 4*B := by
  rw [mul_comm (period B H), period, mul_add, mul_one]
  have := Nat.mod_add_div (3*B-1) H
  have := Nat.mod_lt (3*B-1) hH
  omega

/-- Choose a best residue separately at every distance, counting marks, not cuts. -/
theorem thin (M : Finset (Mark ι)) (D : Mark ι → ℕ) (hH : 0 < H)
    (hD : ∀ m ∈ M, H ≤ D m) :
    ∃ r : ℕ → ℕ, let R := M.filter fun m => m.1 % period (D m) H = r (D m)
                 M.card * H ≤ 4 * ∑ m ∈ R, D m := by
  let C (d i : ℕ) := ((M.filter fun m => D m = d).filter fun m => m.1 % period d H = i).card
  have hmax (d : ℕ) := exists_max_image (range (period d H)) (C d) (by
    exact ⟨0, mem_range.mpr (Nat.succ_pos _)⟩)
  choose r _ hr using hmax
  refine ⟨r, ?_⟩
  let R := M.filter fun m => m.1 % period (D m) H = r (D m)
  have hm : ∀ m ∈ M, D m ∈ M.image D := fun _ hm => mem_image_of_mem D hm
  have hR : ∀ m ∈ R, D m ∈ M.image D := fun m h => hm m (mem_filter.mp h).1
  change M.card * H ≤ 4 * ∑ m ∈ R, D m
  rw [show M.card * H = ∑ _m ∈ M, H by simp, ← sum_fiberwise_of_maps_to hm,
    ← sum_fiberwise_of_maps_to hR, mul_sum]
  apply sum_le_sum
  intro d hd
  have hd' : H ≤ d := by
    obtain ⟨m, h, rfl⟩ := mem_image.mp hd
    exact hD _ h
  let S := M.filter fun m => D m = d
  have hf : ∀ m ∈ S, m.1 % period d H ∈ range (period d H) :=
    fun m _ => mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))
  have hs : S.card ≤ period d H * C d (r d) := by
    have hz := sum_le_sum (hr d)
    have he := sum_fiberwise_of_maps_to hf (fun _ => (1:ℕ))
    simp only [sum_const, smul_eq_mul, mul_one] at he
    rw [← he]
    simpa only [C, S, sum_const, card_range, smul_eq_mul] using hz
  have he : R.filter (fun m => D m = d) = S.filter (fun m => m.1 % period d H = r d) := by
    ext m
    by_cases hx : D m = d <;> simp [R, S, hx]
  rw [he, sum_const, smul_eq_mul]
  have e : ∑ m ∈ S.filter (fun m => m.1 % period d H = r d), D m = C d (r d) * d := by
    rw [sum_congr rfl (g := fun _ => d) (fun m h => (mem_filter.mp (mem_filter.mp h).1).2)]
    simp [C]
  rw [e]
  refine (Nat.mul_le_mul_right H hs).trans ?_
  nlinarith [Nat.mul_le_mul_right (C d (r d)) (period_bounds hH hd').2]

theorem windows_separated {i j : ℕ} (hH : 0 < H) (hB : H ≤ B) (hij : i < j)
    (hr : i % period B H = j % period B H) : i*H + 3*B ≤ j*H := by
  have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) ((Nat.modEq_iff_dvd' hij.le).mp hr)
  have := Nat.mul_le_mul_right H hd
  rw [Nat.sub_mul] at this
  have := (period_bounds hH hB).1
  omega

/-- Round both ends inward to whole batches. -/
def trimmed (a B h : ℕ) : Finset ℕ :=
  Ioc (h*((a-B+h-1)/h)) (h*((a-B/2)/h))

theorem trimmed_bounds {a : ℕ} (hh : 0 < h) (ha : B ≤ a) :
    trimmed a B h ⊆ Ioc (a-B) (a-B/2) ∧ B ≤ 2*(trimmed a B h).card + 4*h := by
  have := Nat.div_add_mod (a-B+h-1) h
  have := Nat.mod_lt (a-B+h-1) hh
  have := Nat.div_add_mod (a-B/2) h
  have := Nat.mod_lt (a-B/2) hh
  unfold trimmed
  rw [Nat.card_Ioc]
  exact ⟨fun i hi => mem_Ioc.mpr (by obtain ⟨_, _⟩ := mem_Ioc.mp hi; omega), by omega⟩

theorem dyadic_gap {i j : ℕ} (hij : i < j) : 2*(2^i*G) ≤ 2^j*G := by
  rw [← mul_assoc, mul_comm 2, ← pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hij)


/-- Mark tests are subsets of the conditioned inside pools, outside the
    corresponding restart sets, and pairwise disjoint within each draw. -/
structure Valid (M : Finset (Mark ι)) (V : ι → Finset (Fin n)) (U : ℕ → Finset (Fin n))
    (T : Mark ι → Finset (Fin n)) : Prop where
  inside : ∀ m ∈ M, T m ⊆ V m.2
  outside : ∀ m ∈ M, Disjoint (T m) (U m.1)
  separate : ∀ m ∈ M, ∀ z ∈ M, m ≠ z → m.2 = z.2 → Disjoint (T m) (T z)

variable {M : Finset (Mark ι)} {V : ι → Finset (Fin n)} {U : ℕ → Finset (Fin n)}
  {pos : ℕ → Fin n} {a : ι → ℕ}

/-- The endpoint is a function of the original draw index, shared by all marks.
    Position labels are injective only through the actual list length. -/
theorem distant (hH : 0 < H) (hh : 0 < h) {d : Mark ι → ℕ}
    (D : Mark ι → ℕ) (hD : ∀ m ∈ M, D m = 2^(d m)*G)
    (hsize : ∀ m ∈ M, H ≤ D m ∧ 12*h + 30*l ≤ D m)
    (window : ∀ m ∈ M, m.1*H + D m ≤ a m.2 ∧ a m.2 < m.1*H + 2*D m)
    (endpoint : ∀ m ∈ M, a m.2 ≤ t ∧ (Ioc 0 (a m.2)).image pos ⊆ V m.2)
    (inj : Set.InjOn pos ↑(Ioc 0 t))
    (adds : ∀ m ∈ M, ((Ioc (m.1*H) t).image pos ∩ U m.1).card ≤ 5*l)
    (r : ℕ → ℕ) (res : ∀ m ∈ M, m.1 % period (D m) H = r (D m)) :
    let T := fun m : Mark ι => (trimmed (a m.2) (D m) h).image pos \ U m.1
    Valid M V U T ∧ ∀ m ∈ M, D m ≤ 3*(T m).card := by
  let I (m : Mark ι) := trimmed (a m.2) (D m) h
  have hI (m) (hm : m ∈ M) := trimmed_bounds (B := D m) (a := a m.2) hh
    (by have := (window m hm).1; omega)
  have hpos (m) (hm : m ∈ M) (x) (hx : x ∈ I m) :
      m.1*H < x ∧ x ≤ a m.2 ∧ x ∈ Ioc 0 t := by
    obtain ⟨_, _⟩ := mem_Ioc.mp ((hI m hm).1 hx)
    have := (window m hm).1
    have := (endpoint m hm).1
    rw [mem_Ioc]
    omega
  constructor
  · constructor
    · intro m hm
      refine sdiff_subset.trans ((image_mono pos ?_).trans (endpoint m hm).2)
      exact fun x hx => mem_Ioc.mpr
        ⟨(mem_Ioc.mp (hpos m hm x hx).2.2).1, (hpos m hm x hx).2.1⟩
    · exact fun _ _ => sdiff_disjoint
    · intro m hm z hz hne he
      apply disjoint_left.mpr
      intro v hv hw
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_sdiff.mp hv).1
      obtain ⟨y, hy, hyx⟩ := mem_image.mp (mem_sdiff.mp hw).1
      obtain rfl := inj (hpos z hz y hy).2.2 (hpos m hm x hx).2.2 hyx
      have h1 := mem_Ioc.mp ((hI m hm).1 hx)
      have h2 := mem_Ioc.mp ((hI z hz).1 hy)
      have h3 := window m hm
      have h4 := window z hz
      rw [he] at h1 h3
      rcases lt_trichotomy (d m) (d z) with hd|hd|hd
      · have h := dyadic_gap (G := G) hd
        rw [← hD m hm, ← hD z hz] at h
        omega
      · have hd' : D m = D z := by rw [hD m hm, hD z hz, hd]
        have hr := res z hz
        rw [← hd'] at hr
        have eq := (res m hm).trans hr.symm
        have ne : m.1 ≠ z.1 := fun hh' => hne (Prod.ext hh' he)
        rcases ne.lt_or_gt with hj|hj
        · have := windows_separated hH (hsize m hm).1 hj eq
          omega
        · have := windows_separated hH (hsize m hm).1 hj eq.symm
          omega
      · have h := dyadic_gap (G := G) hd
        rw [← hD z hz, ← hD m hm] at h
        omega
  · intro m hm
    have hs : I m ⊆ Ioc (m.1*H) t := fun x hx => mem_Ioc.mpr
      ⟨(hpos m hm x hx).1, (mem_Ioc.mp (hpos m hm x hx).2.2).2⟩
    have hdrop := (card_le_card (inter_subset_inter (image_mono pos hs) (Finset.Subset.refl _))).trans
      (adds m hm)
    have he := card_sdiff_add_card_inter ((I m).image pos) (U m.1)
    rw [card_image_of_injOn (inj.mono (fun x hx => (hpos m hm x hx).2.2))] at he
    have := (hI m hm).2
    have := (hsize m hm).2
    change D m ≤ 3*((I m).image pos \ U m.1).card
    unfold I at *
    omega

theorem near (O : ℕ → Finset (Fin n))
    (endpoint : ∀ m ∈ M, m.1*H < a m.2 ∧ a m.2 ≤ t ∧ (Ioc 0 (a m.2)).image pos ⊆ V m.2)
    (inj : Set.InjOn pos ↑(Ioc 0 t))
    (omitted : ∀ m ∈ M, O m.1 ⊆ (Ioc ((m.1-1)*H) (m.1*H)).image pos \ U m.1) :
    Valid M V U (fun m => O m.1) := by
  have hp (m) (hm : m ∈ M) (v) (hv : v ∈ O m.1) :
      ∃ x ∈ Ioc 0 t, x ≤ a m.2 ∧ (m.1-1)*H < x ∧ x ≤ m.1*H ∧ pos x = v := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_sdiff.mp (omitted m hm hv)).1
    have := mem_Ioc.mp hx
    have := endpoint m hm
    exact ⟨x, mem_Ioc.mpr (by omega), by omega, by omega, by omega, rfl⟩
  constructor
  · intro m hm v hv
    obtain ⟨x, hx, hxa, _, _, rfl⟩ := hp m hm v hv
    exact (endpoint m hm).2.2 (mem_image_of_mem _ (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, hxa⟩))
  · exact fun m hm => Disjoint.mono_left (omitted m hm) sdiff_disjoint
  · intro m hm z hz hne he
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨x, hx, _, h1, h2, rfl⟩ := hp m hm v hv
    obtain ⟨y, hy, _, h3, h4, e⟩ := hp z hz _ hw
    have := inj hy hx e
    have ne : m.1 ≠ z.1 := fun h => hne (Prod.ext h he)
    rcases ne.lt_or_gt with h|h
    · have := Nat.mul_le_mul_right H (show m.1 ≤ z.1-1 by omega)
      omega
    · have := Nat.mul_le_mul_right H (show z.1 ≤ m.1-1 by omega)
      omega

abbrev Row (n k : ℕ) := Fin (n*2^k)

def tests (M : Finset (Mark (Row n k))) (T : Mark (Row n k) → Finset (Fin n)) (i : Row n k) :=
  (M.filter fun m => m.2 = i).biUnion T

variable {A : Finset (Mark (Row n k))} {T : Mark (Row n k) → Finset (Fin n)}
  {pool : Row n k → Finset (Fin n)}

theorem Valid.test_subset (v : Valid A pool U T) (i : Row n k) : tests A T i ⊆ pool i := by
  intro x hx
  obtain ⟨m, hm, h⟩ := mem_biUnion.mp hx
  obtain ⟨hm0, rfl⟩ := mem_filter.mp hm
  exact v.inside m hm0 h

theorem Valid.test_card (v : Valid A pool U T) (i : Row n k) :
    (tests A T i).card = ∑ m ∈ A with m.2 = i, (T m).card := by
  apply card_biUnion
  intro m hm z hz hne
  obtain ⟨hm0, rfl⟩ := mem_filter.mp hm
  exact v.separate _ hm0 _ (mem_filter.mp hz).1 hne (mem_filter.mp hz).2.symm

/-- The mean counts every tested coordinate exactly once within each draw. -/
theorem Valid.mean (v : Valid A pool U T) {e : Row n k → ℕ}
    (hn : 0 < n) (hv : ∀ i, 0 < (pool i).card)
    (light : ∀ m ∈ A, 2*e m.2 ≤ k ∧ 2*(pool m.2).card ≤ n) :
    ((k:ℝ) / n) * (∑ m ∈ A, ((T m).card : ℝ)) ≤
      ∑ i, (↑(k-e i : ℕ) : ℝ) * ((tests A T i).card / ((pool i).card : ℝ)) := by
  rw [← sum_fiberwise A Prod.snd, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [v.test_card, Nat.cast_sum]
  by_cases h : (A.filter fun m => m.2 = i).Nonempty
  · obtain ⟨m, hm⟩ := h
    obtain ⟨hm0, rfl⟩ := mem_filter.mp hm
    obtain ⟨h1, h2⟩ := light m hm0
    have h3 : k * (pool m.2).card ≤ (k-e m.2)*n := by
      have he : k ≤ 2*(k-e m.2) := by omega
      nlinarith [Nat.mul_le_mul_right (pool m.2).card he, Nat.mul_le_mul_left (k-e m.2) h2]
    have h4 : (k:ℝ)/n ≤ (↑(k-e m.2 : ℕ) : ℝ)/(pool m.2).card :=
      (div_le_div_iff₀ (by positivity) (by exact_mod_cast hv m.2)).mpr (by exact_mod_cast h3)
    rw [← mul_div_assoc, mul_comm (↑(k-e m.2 : ℕ) : ℝ), mul_div_assoc, mul_comm ((k:ℝ)/n)]
    exact mul_le_mul_of_nonneg_left h4 (sum_nonneg fun _ _ => by positivity)
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

/-- For a fixed list of marks it suffices to bound the observed total outside
    their restart sets. The law conditions only on the row description. -/
theorem Valid.conditional (v : Valid A pool U T) (P : Row n k → Finset (Fin n)) {e : Row n k → ℕ}
    (he : ∀ i, e i ≤ k) (hn : 0 < n) (hv : ∀ i, 0 < (pool i).card)
    (light : ∀ m ∈ A, 2*e m.2 ≤ k ∧ 2*(pool m.2).card ≤ n)
    (u μ : ℝ) (hμ : μ ≤ ((k:ℝ)/n) * ∑ m ∈ A, ((T m).card : ℝ)) :
    (((rowSamples pool P e).filter (fun ω =>
      (∑ m ∈ A, (((ω m.2).1.val \ U m.1).card : ℝ)) ≤ u)).card : ℝ) ≤
      (rowSamples pool P e).card * exp (u - (1-exp (-1))*μ) := by
  refine le_trans ?_ ((conditional_hits pool P (tests A T) e he v.test_subset hv u).trans ?_)
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro ω h
    obtain ⟨hw, hu⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hw, le_trans ?_ hu⟩
    unfold hitTotal
    rw [← sum_fiberwise A Prod.snd]
    refine sum_le_sum fun i _ => ?_
    rw [tests, inter_biUnion, ← Nat.cast_sum]
    apply Nat.cast_le.mpr
    refine card_biUnion_le.trans (sum_le_sum fun m hm => ?_)
    obtain ⟨hm0, rfl⟩ := mem_filter.mp hm
    apply card_le_card
    intro x hx
    obtain ⟨hx, hT⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1, disjoint_left.mp (v.outside m hm0) hT⟩
  · have hn' : 0 ≤ 1-exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (hμ.trans (v.mean hn hv light)) hn') _)) (by positivity)

/-- The raw lower bounds on the pre-thinning mark count and on retained
    distances give the distant mean used in Valid.conditional. -/
theorem distant_mean {b m : ℕ} (hn : 0 < n) (hh : 0 < h) (hk : n ≤ h*k)
    (marks : b*l ≤ 5*m) {D : Mark (Row n k) → ℕ}
    (kept : m*H ≤ 4 * ∑ z ∈ A, D z) (size : ∀ z ∈ A, D z ≤ 3*(T z).card) :
    (b : ℝ)*l*H / (60*h) ≤ ((k:ℝ)/n) * ∑ z ∈ A, ((T z).card : ℝ) := by
  have hc : b*l*H ≤ 60 * ∑ z ∈ A, (T z).card := by
    have hd := sum_le_sum size
    rw [← mul_sum] at hd
    linarith [Nat.mul_le_mul_right H marks]
  have ht : b*l*H*n ≤ 60*h*(k * ∑ z ∈ A, (T z).card) := by
    refine (Nat.mul_le_mul hc hk).trans_eq ?_
    ring
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (60 * (h:ℝ))]
  exact_mod_cast ht

theorem near_mean {b : ℕ} (marks : b*l ≤ 3*A.card)
    (size : ∀ z ∈ A, 3*l ≤ (T z).card) :
    ((k:ℝ)/n) * (b*l^2 : ℕ) ≤ ((k:ℝ)/n) * ∑ z ∈ A, ((T z).card : ℝ) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  refine le_trans ?_ (sum_le_sum size)
  rw [sum_const, smul_eq_mul]
  linarith [Nat.mul_le_mul_right l marks]

end ProofComplexity.Cut
