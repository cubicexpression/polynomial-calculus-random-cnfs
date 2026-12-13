module
public import ProofComplexity.RoundTwo
public import ProofComplexity.Adversary

/-! Width and room in the Round 14 adversary, including the floor n/3. -/
@[expose] public section
namespace ProofComplexity
open Real Filter Topology
open scoped Classical
universe u

def guardWidth (n : ℕ) := Nat.log 2 n / 4

theorem guard_width_bounds {n : ℕ} (hn : 16 ≤ n) :
    let k := guardWidth n
    1 ≤ k ∧ 2^(4*k) ≤ n ∧ n ≤ 2^(8*k) := by
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^4 ≤ n from hn)
  unfold guardWidth
  exact ⟨by omega, (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans
    (Nat.pow_log_le_self _ (by omega)), (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))⟩

private theorem shifted_width (f : ℕ → ℕ) (hf : ∀ n, 16 ≤ n → n ≤ f n ∧ f n ≤ 4*n) :
    LogWidth (fun n => guardWidth (f n)) := by
  refine ⟨1/8,1,by norm_num,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 16] with n hn
  obtain ⟨h1,h2⟩ := hf n hn
  obtain ⟨hk,lo,hi⟩ := guard_width_bounds (hn.trans h1)
  have hkn : guardWidth (f n) ≤ n := by
    have := Nat.log_le_self 2 (f n)
    unfold guardWidth
    omega
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl := log_le_log hn' (show (n:ℝ) ≤ 2^(8*guardWidth (f n)) by exact_mod_cast h1.trans hi)
  have hu := log_le_log (by positivity : (0:ℝ) < 2^(4*guardWidth (f n)))
    (show (2:ℝ)^(4*guardWidth (f n)) ≤ (n:ℝ)^2 by
      exact_mod_cast (lo.trans (h2.trans (by nlinarith))))
  rw [log_pow] at hl
  rw [log_pow,log_pow] at hu
  push_cast at hl hu
  have hlo := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
  rw [log_div one_ne_zero (by norm_num),log_one] at hlo
  have hhi := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hnn := Nat.cast_nonneg (α := ℝ) (guardWidth (f n))
  exact ⟨hk,hkn,by nlinarith,by nlinarith⟩

theorem guard_log_width : LogWidth guardWidth :=
  shifted_width id (fun _ _ => ⟨le_rfl,by simp; omega⟩)

/-- The base uses the ambient width. All three residue classes of n modulo
    three are covered, rather than choosing an arbitrary subsequence. -/
theorem guard_base_likely (q : ℕ) (hq : q ≤ 1) :
    ∀ᶠ n in atTop, 1/2 ≤ prob (Success.{u} (twinCut (n/3) (guardWidth n-q)) :
      Sample (n/3) (guardWidth n-q) → Prop) := by
  have he : ∀ᶠ N in atTop, ∀ i : Fin 3,
      1/2 ≤ prob (Success.{u} (twinCut N (guardWidth (3*N+i.val)-q)) :
        Sample N (guardWidth (3*N+i.val)-q) → Prop) := by
    apply eventually_all.mpr
    intro i
    have hw := shifted_width (fun N => 3*N+i.val) (by intro N h; omega)
    let f := fun N => guardWidth (3*N+i.val)
    have hw' : LogWidth (fun N => f N - q) := by
      have hh : LogWidth f := hw
      have ht := hh.tends.eventually (eventually_ge_atTop 2)
      obtain ⟨a,b,ha,hb,h⟩ := hh
      refine ⟨a/2,b,by positivity,hb,?_⟩
      filter_upwards [h,ht] with N hn hN
      change 2 ≤ f N at hN
      have h1 : (f N:ℝ) ≤ 2*↑(f N-q:ℕ) := by exact_mod_cast (by omega : f N ≤ 2*(f N-q))
      exact ⟨by omega,(Nat.sub_le _ _).trans hn.2.1,by linarith [hn.2.2.1],
        (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hn.2.2.2⟩
    exact (round_two.{u} _ hw').eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop (3*N)] with n hn
  exact (congrArg (fun m => 1/2 ≤ prob (Success.{u} (twinCut (n/3) (guardWidth m-q)) :
    Sample (n/3) (guardWidth m-q) → Prop)) (Nat.div_add_mod n 3)).mp
      (hN (n/3) (by omega) ⟨n%3,by omega⟩)

private theorem occurrence_room {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n in atTop, let k := guardWidth n
                  (4*k)^2 ≤ n/8 ∧ 2*k*(256*k*2^k) < descentSlack C n k := by
  have ht := guard_log_width.tends
  have hm := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ)<2)).comp ht
  filter_upwards [eventually_ge_atTop 16, hm.eventually
    (ge_mem_nhds (by positivity : (0:ℝ)<C/2048)),ht.eventually (eventually_ge_atTop 8)] with n hn hsmall hk
  intro k
  have hlo : (2^k)^4 ≤ n := by rw [← pow_mul,mul_comm k]; exact (guard_width_bounds hn).2.1
  have hk2 : k ≤ 2^k := Nat.lt_two_pow_self.le
  have hbig : 256 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ k from hk)
  constructor
  · rw [Nat.le_div_iff_mul_le (by decide : 0 < 8)]
    calc
      _ = 128*k^2 := by ring
      _ ≤ (2^k)^2*(2^k)^2 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left hk2 _)
      _ ≤ n := by rw [← pow_add]; exact hlo
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hx : (k:ℝ)^(2/3:ℝ) ≤ k := rpow_le_self_of_one_le hk' (by norm_num)
    change (k:ℝ)^3/2^k ≤ C/2048 at hsmall
    have h1 := (div_le_iff₀ (by positivity : (0:ℝ)<2^k)).mp hsmall
    have h2 : ((2:ℝ)^k)^2 ≤ n := by
      exact_mod_cast ((Nat.pow_le_pow_right (by positivity : 0 < 2^k) (by decide : 2 ≤ 4)).trans hlo)
    have h3 : 1024*(k:ℝ)^3*2^k ≤ C/2*n := by
      linarith only [mul_le_mul_of_nonneg_right h1 (show (0:ℝ)≤2^k by positivity),
        mul_le_mul_of_nonneg_left h2 hc.le]
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    push_cast
    have h4 : (1:ℝ) ≤ k*(k:ℝ)*2^k := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hk' hk') (one_le_pow₀ (by norm_num))
    refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
    linarith only [h3,mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) k),
      show 0 ≤ (k:ℝ)^3*2^k by positivity]

theorem guard_parameters {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n in atTop, let k := guardWidth n
                  let r := descentSlack C n k
                  8 ≤ k ∧ (4*k)^2 ≤ n/8 ∧ n ≤ 2^(8*k) ∧ 16*(n/8) ≥ n ∧
                    n/3+n/8 ≤ descentTop C n k ∧ n/3+n/8+descentTop C n k ≤ n ∧
                    (r:ℝ) ≤ twinCut (n/3) k ∧ 2*k*(256*k*2^k) < r := by
  have ht := (tendsto_natCast_atTop_iff (R := ℝ)).mpr guard_log_width.tends
  have hx := (tendsto_rpow_atTop (show 0 < (2/3:ℝ) by norm_num)).comp ht
  filter_upwards [occurrence_room hc, descent_rounding guard_log_width hc,
    eventually_ge_atTop 100, guard_log_width.tends.eventually (eventually_ge_atTop 10000),
    hx.eventually (eventually_ge_atTop (100*C))] with n hn hd hn' hk hp
  intro k r
  change 100*C ≤ (k:ℝ)^(2/3:ℝ) at hp
  change 10000 ≤ k at hk
  have hn0 : 100 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hpow : 0 < (k:ℝ)^(2/3:ℝ) := by linarith
  have hsmall : C*n/(k:ℝ)^(2/3:ℝ) ≤ n/100 := (div_le_iff₀ hpow).mpr
    (by linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) n)])
  have htop := hd.1
  change 2*descentTop C n k ≤ n at htop
  refine ⟨by omega, hn.1, (guard_width_bounds (by omega : 16 ≤ n)).2.2, by omega,
    ?_,by omega, ?_, hn.2⟩
  · refine le_trans ?_ (Nat.le_add_right ⌊targetCut C n k⌋₊ (descentSlack C n k))
    apply Nat.le_floor
    have h : 24 * (↑(n/3:ℕ)+↑(n/8:ℕ) : ℝ) ≤ 11*n := by
      exact_mod_cast (by omega : 24*(n/3+n/8) ≤ 11*n)
    rw [targetCut, Nat.cast_add]
    linarith
  · have hr : (r:ℝ) ≤ (C/2)*n/(k:ℝ)^(2/3:ℝ) := Nat.floor_le (by positivity)
    rw [show C/2*n/(k:ℝ)^(2/3:ℝ) = C*n/(k:ℝ)^(2/3:ℝ)/2 by ring] at hr
    have hN : (n:ℝ) ≤ 4*↑(n/3:ℕ) := by exact_mod_cast (by omega : n ≤ 4*(n/3))
    have hs : 100 ≤ sqrt k :=
      (le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact_mod_cast hk)
    have he : (118/100:ℝ)*↑(n/3:ℕ)/sqrt k ≤ ↑(n/3:ℕ)/4 := by
      rw [div_le_iff₀ (by linarith : 0 < sqrt k)]
      nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (n/3))]
    unfold twinCut
    linarith

end ProofComplexity
