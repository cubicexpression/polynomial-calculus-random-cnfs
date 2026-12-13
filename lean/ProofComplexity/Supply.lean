module
public import ProofComplexity.Incidence

/-! Finite supply of distinct supports with bounded occurrences for Round 14.
    The list length q need not equal the benchmark sample length. -/
@[expose] public section
namespace ProofComplexity
open Finset Real
open scoped Classical
variable {N k q : ℕ}

private theorem support_room (hk : 8 ≤ k) (hn : (4*k)^2 ≤ N) (hq : q ≤ 16*N*2^k) :
    8*q^2 ≤ N.choose k := by
  have hn' : 1024 ≤ N := (show 1024 ≤ (4*k)^2 by nlinarith).trans hn
  have hkn : 4*k ≤ N := by nlinarith
  have hpow : N^4 * (4*k)^k ≤ N^k := by
    rw [← Nat.sub_add_cancel hk, pow_add, pow_add, Nat.sub_add_cancel hk]
    have h8 : (4*k)^8 ≤ N^4 := by
      rw [show 8 = 2*4 by rfl, pow_mul]
      exact Nat.pow_le_pow_left hn _
    calc
      _ ≤ N^4 * (N^(k-8) * N^4) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.pow_le_pow_left hkn _) h8)
      _ = _ := by ring
  have ha : N^4 * 4^k ≤ N.choose k := by
    have hpN : 0 < N := by omega
    have hpk : 0 < k := by omega
    have hf := choose_frac_le k (show k ≤ N by omega)
    rw [Nat.choose_self, Nat.cast_one, div_pow, ← mul_div_assoc,
      le_div_iff₀ (by positivity), one_mul] at hf
    have h : N^k ≤ N.choose k * k^k := by exact_mod_cast hf
    apply le_of_mul_le_mul_right _ (by positivity : 0 < k^k)
    rw [mul_assoc, ← mul_pow]
    exact hpow.trans h
  refine le_trans ?_ ha
  calc
    _ ≤ 8*(16*N*2^k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)
    _ = (2048*N^2)*4^k := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm k, pow_mul]
      ring
    _ ≤ _ := by
      have hx : 2048 ≤ N^2 := by nlinarith
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right (N^2) hx).trans_eq (by ring))

private theorem support_loss (hroom : 8*q^2 ≤ N.choose k) :
    8 * Fintype.card {ω : Fin q → Draw N k // ¬ Function.Injective (fun i => (ω i).1.val)} ≤
      Fintype.card (Fin q → Draw N k) := by
  by_cases hq : 2 ≤ q
  · let t := N.choose k * 2^k
    have h : Fintype.card {ω : Fin q → Draw N k // ¬ Function.Injective (fun i => (ω i).1.val)} ≤
        q^2 * (N.choose k * ((2^k)^2 * t^(q-2))) := by
      refine count_cover (α := Fin q → Draw N k) ((univ : Finset (Fin q)).powersetCard 2)
        (fun I ω => ∃ x : Support N k, ∀ j ∈ I, (ω j).1.val = x.val) ?_ ?_ ?_
      · rw [card_powersetCard, card_univ, Fintype.card_fin]
        exact Nat.choose_le_pow _ _
      · intro ω h
        unfold Function.Injective at h
        push Not at h
        obtain ⟨i,j,he,hn⟩ := h
        exact ⟨{i,j}, mem_powersetCard.mpr ⟨subset_univ _, card_pair hn⟩, (ω j).1, by simp [he]⟩
      intro I hi
      refine count_cover (α := Fin q → Draw N k) (univ : Finset (Support N k))
        (fun x ω => ∀ j ∈ I, (ω j).1.val = x.val) (by rw [card_univ, card_support]) (by simp) ?_
      intro x _
      let D := fun y : Draw N k => y.1.val = x.val
      refine (Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun j y => j ∈ I → D y))).le.trans ?_
      have h (j : Fin q) : Fintype.card {y : Draw N k // j ∈ I → D y} =
          if j ∈ I then Fintype.card {y // D y} else Fintype.card (Draw N k) := by
        by_cases hj : j ∈ I <;> simp [hj]
      rw [Fintype.card_pi]
      simp only [h]
      rw [prod_ite, card_draw, show univ.filter (fun i => i ∉ I) = Iᶜ by ext; simp]
      simp only [filter_mem_eq_inter, univ_inter, prod_const, card_compl, Fintype.card_fin,
        (mem_powersetCard.mp hi).2]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (signs_le k x.val x.property.le) 2)
    refine (Nat.mul_le_mul_left 8 h).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, card_draw, ← mul_assoc]
    refine (Nat.mul_le_mul_right _ hroom).trans_eq ?_
    change _ = t^q
    conv => rhs; rw [← Nat.sub_add_cancel hq, pow_add]
    unfold t
    ring
  · have he : ∀ ω : Fin q → Draw N k, Function.Injective (fun i => (ω i).1.val) :=
      fun _ i j _ => Fin.ext (by omega)
    simp [he]

private theorem one_draw (i : Fin N) (hk : 0 < k) (hn : 0 < N) :
    (∑ x : Draw N k, if i ∈ x.1.val then (2:ℝ) else 1) ≤
      Fintype.card (Draw N k) * ((k:ℝ)/N+1) := by
  have hd : Fintype.card {x : Draw N k // i ∈ x.1.val} ≤ (N-1).choose (k-1) * 2^k := by
    refine count_cover (α := Draw N k) ((univ.erase i).powersetCard (k-1))
      (fun T x => x.1.val = insert i T) (by simp) ?_ ?_
    · intro x hx
      refine ⟨x.1.val.erase i, mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _), ?_⟩,
        (insert_erase hx).symm⟩
      rw [card_erase_of_mem hx, x.1.property]
    · intro T ht
      exact signs_le _ _ ((card_insert_le _ _).trans (by have := (mem_powersetCard.mp ht).2; omega))
  have he : N * (N-1).choose (k-1) = N.choose k * k := by
    simpa only [Nat.sub_add_cancel hk, Nat.sub_add_cancel hn] using
      Nat.add_one_mul_choose_eq (N-1) (k-1)
  rw [mul_add, mul_one, ← mul_div_assoc]
  have hid (x : Draw N k) : (if i ∈ x.1.val then (2:ℝ) else 1) =
      (if i ∈ x.1.val then (1:ℝ) else 0) + 1 := by split <;> norm_num
  simp only [hid, sum_add_distrib, ← sum_filter, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.card_subtype] at hd
  refine add_le_add_left ?_ _
  rw [le_div_iff₀ (by positivity), card_draw]
  have h := Nat.mul_le_mul_right N hd
  rw [mul_right_comm _ (2^k), mul_comm ((N-1).choose (k-1)) N, he, mul_right_comm (N.choose k)] at h
  exact_mod_cast h

private theorem moment_growth (hk : 8 ≤ k) (hn : 0 < N) (hn' : N ≤ 2^(8*k))
    (hq : q ≤ 16*N*2^k) :
    (8:ℝ)*N*((k:ℝ)/N+1)^q ≤ 2^(128*k*2^k) := by
  have hlog : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at h
    norm_num at h
    linarith
  have hm : (q:ℝ)*((k:ℝ)/N) ≤ 16*k*2^k := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h : (q:ℝ) ≤ 16*N*(2:ℝ)^k := by exact_mod_cast hq
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (k:ℝ))).trans_eq (by ring)
  have he : ((k:ℝ)/N+1)^q ≤ (2:ℝ)^(32*k*2^k) := by
    refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _).trans ?_
    rw [← exp_nat_mul, ← exp_log (by positivity : (0:ℝ) < 2^(32*k*2^k)), log_pow, exp_le_exp]
    push_cast
    refine hm.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (k:ℝ)*2^k by positivity)]
  have hn2 : (N:ℝ) ≤ 2^(8*k) := by exact_mod_cast hn'
  have hl : k ≤ k*2^k := Nat.le_mul_of_pos_right _ (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hn2 (by norm_num : (0:ℝ) ≤ 8)) he
    (by positivity) (by positivity)).trans ?_
  rw [show (8:ℝ) = 2^3 by norm_num, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

private def hits (i : Fin N) (ω : Fin q → Draw N k) :=
  (univ.filter fun j => i ∈ (ω j).1.val).card

private theorem hit_loss (hk : 8 ≤ k) (hn : 0 < N) (hn' : N ≤ 2^(8*k))
    (hq : q ≤ 16*N*2^k) (i : Fin N) :
    8*N* (univ.filter (fun ω : Fin q → Draw N k => 128*k*2^k < hits i ω)).card ≤
      Fintype.card (Fin q → Draw N k) := by
  let M := Fintype.card (Draw N k)
  let H := univ.filter fun ω : Fin q → Draw N k => 128*k*2^k < hits i ω
  have hs : (H.card:ℝ) * 2^(128*k*2^k) ≤ (M:ℝ)^q * ((k:ℝ)/N + 1)^q := by
    calc
      _ = ∑ _ω ∈ H, (2:ℝ)^(128*k*2^k) := by simp
      _ ≤ ∑ ω ∈ H, (2:ℝ)^(hits i ω) :=
        sum_le_sum fun ω hω => pow_le_pow_right₀ (by norm_num) (mem_filter.mp hω).2.le
      _ ≤ ∑ ω : Fin q → Draw N k, (2:ℝ)^(hits i ω) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ = ∏ _j : Fin q, ∑ x : Draw N k, if i ∈ x.1.val then (2:ℝ) else 1 := by
        rw [Fintype.prod_sum]
        refine sum_congr rfl fun ω _ => ?_
        rw [prod_ite]
        simp [hits]
      _ ≤ _ := by
        rw [prod_const, card_univ, Fintype.card_fin, ← mul_pow]
        exact pow_le_pow_left₀ (sum_nonneg fun x _ => by split <;> norm_num)
          (one_draw i (by omega) hn) _
  have h : (8:ℝ)*N*H.card ≤ (M:ℝ)^q := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^(128*k*2^k))
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (moment_growth hk hn hn' hq) (by positivity)
  rw [Fintype.card_fun, Fintype.card_fin]
  exact_mod_cast h

/-- A set containing at least half of all signed lists contains a list with
    no support collision and with low multiplicity at every variable. -/
theorem draw_supply (hk : 8 ≤ k) (hn : (4*k)^2 ≤ N) (hn' : N ≤ 2^(8*k))
    (hq : q ≤ 16*N*2^k) (E : (Fin q → Draw N k) → Prop)
    (he : (Fintype.card (Fin q → Draw N k):ℝ)/2 ≤ Fintype.card {ω // E ω}) :
    ∃ ω, E ω ∧ Function.Injective (fun i => (ω i).1.val) ∧
      ∀ x : Fin N, (univ.filter fun i => x ∈ (ω i).1.val).card ≤ 128*k*2^k := by
  have hkn : k ≤ N := by nlinarith
  have hn0 : 0 < N := by omega
  let M := Fintype.card (Fin q → Draw N k)
  let D := univ.filter fun ω : Fin q → Draw N k => ¬ Function.Injective (fun i => (ω i).1.val)
  let H := fun i : Fin N => univ.filter fun ω : Fin q → Draw N k => 128*k*2^k < hits i ω
  have hm : 0 < M := by
    unfold M
    rw [Fintype.card_fun, card_draw]
    have := Nat.choose_pos hkn
    positivity
  have hd : 8*D.card ≤ M := by
    have h := support_loss (support_room hk hn hq)
    rw [Fintype.card_subtype] at h
    exact h
  have hh : 8*(univ.biUnion H).card ≤ M := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    apply le_of_mul_le_mul_left _ hn0
    rw [← mul_assoc, mul_comm N, mul_sum]
    refine (sum_le_sum (s := univ) (fun i _ => hit_loss hk hn0 hn' hq i)).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  by_contra! hf
  have hsub : univ.filter E ⊆ D ∪ univ.biUnion H := by
    intro ω hω
    refine mem_union.mpr (or_iff_not_imp_left.mpr ?_)
    intro h
    have hi : Function.Injective (fun i => (ω i).1.val) := by
      by_contra hn
      exact h (mem_filter.mpr ⟨mem_univ _,hn⟩)
    obtain ⟨i,hi'⟩ := hf ω (mem_filter.mp hω).2 hi
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi'⟩⟩
  rw [Fintype.card_subtype, div_le_iff₀ (by norm_num : (0:ℝ) < 2)] at he
  have hmass : M ≤ (univ.filter E).card*2 := by exact_mod_cast he
  have hbad := (card_le_card hsub).trans (card_union_le _ _)
  omega

end ProofComplexity
