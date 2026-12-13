module
public import ProofComplexity.GuardWidth

/-! The original cyclic guard count with a width-(k-1) base. -/
@[expose] public section
namespace ProofComplexity
open Real Filter Topology

theorem cycle_parameters {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n in atTop, let k := guardWidth n
                  let g := ⌈sqrt n⌉₊
                  let r := descentSlack C n k
                  9 ≤ k ∧ n ≤ 2^(8*(k-1)) ∧ 0 < g ∧ n ≤ g^2 ∧ g ≤ n/8 ∧
                    n ≤ 4*(n/3) ∧ (↑(r+g:ℕ):ℝ) ≤ twinCut (n/3) (k-1) ∧
                    2*k*(1024*(k-1)*2^(k-1)+g*2^k) < r := by
  have ht := guard_log_width.tends
  have hm := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)).comp ht
  have hx := (tendsto_rpow_atTop (show 0 < (2/3:ℝ) by norm_num)).comp
    ((tendsto_natCast_atTop_iff (R := ℝ)).mpr ht)
  filter_upwards [eventually_ge_atTop 16, ht.eventually (eventually_ge_atTop 10000),
    hm.eventually (ge_mem_nhds (by positivity : (0:ℝ)<C/8192)),
    hx.eventually (eventually_ge_atTop (100*C))] with n hn hk hsmall hp
  intro k g r
  change 10000 ≤ k at hk
  change 100*C ≤ (k:ℝ)^(2/3:ℝ) at hp
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  have hlo : (2^k)^4 ≤ n := by rw [← pow_mul,mul_comm k]; exact (guard_width_bounds hn).2.1
  have hhi : n ≤ 2^(4*(k+1)) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold k guardWidth; omega))
  have hgc : g ≤ 4*(2^k)^2 := by
    apply Nat.ceil_le.mpr
    apply (sqrt_le_iff.mpr ∘ And.intro (by positivity))
    rw [mul_comm 4, pow_mul, pow_succ] at hhi
    exact_mod_cast hhi.trans_eq (show (2^k*2)^4 = (4*(2^k)^2)^2 by ring)
  have hlarge : 256 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) (show 8 ≤ k by omega)
  have hg : 128*g ≤ n := by
    refine (Nat.mul_le_mul_left _ hgc).trans (le_trans ?_ hlo)
    rw [show 128*(4*(2^k)^2) = 512*(2^k)^2 by ring,show (2^k)^4 = ((2^k)^2)^2 by ring,
      sq ((2^k)^2)]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hs : n ≤ g^2 := by
    have h : (n:ℝ) ≤ (g:ℝ)^2 := (sqrt_le_iff.mp (show sqrt n ≤ (g:ℝ) from Nat.le_ceil _)).2
    exact_mod_cast h
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hpow : 0 < (k:ℝ)^(2/3:ℝ) := by linarith
  refine ⟨by omega,hhi.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    Nat.ceil_pos.mpr (sqrt_pos_of_pos hn0),hs,by omega,by omega,?_,?_⟩
  · have hr : (r:ℝ) ≤ (C/2)*n/(k:ℝ)^(2/3:ℝ) := Nat.floor_le (by positivity)
    have hs' : (C/2)*n/(k:ℝ)^(2/3:ℝ) ≤ n/200 := (div_le_iff₀ hpow).mpr
      (by linarith only [mul_le_mul_of_nonneg_right hp hn0.le])
    have hN : (n:ℝ) ≤ 4*↑(n/3:ℕ) := by exact_mod_cast (by omega : n ≤ 4*(n/3))
    have hG : 128*(g:ℝ) ≤ n := by exact_mod_cast hg
    have hz : 10 ≤ sqrt (↑(k-1:ℕ):ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr
      (by norm_num; exact_mod_cast (by omega : 100 ≤ k-1))
    have he : (118/100:ℝ)*↑(n/3:ℕ)/sqrt (↑(k-1:ℕ):ℝ) ≤ ↑(n/3:ℕ)/4 := by
      rw [div_le_iff₀ (by linarith : 0 < sqrt (↑(k-1:ℕ):ℝ))]
      nlinarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) (n/3))]
    rw [twinCut,Nat.cast_add]
    linarith
  · have hmx : 1024*(k-1)*2^(k-1)+g*2^k ≤ 1028*(2^k)^3 := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 1024
        ((Nat.sub_le k 1).trans Nat.lt_two_pow_self.le)) (Nat.pow_le_pow_right
          (by decide : 0<2) (Nat.sub_le k 1))
      linarith only [h1, Nat.mul_le_mul_right (2^k) hgc, Nat.pow_le_pow_right
        (by positivity : 0 < 2^k) (by decide : 2 ≤ 3)]
    have ho : 2*k*(1024*(k-1)*2^(k-1)+g*2^k)+1 ≤ 4096*k*(2^k)^3 := by
      have hk0 : 0 < k := by omega
      linarith only [Nat.mul_le_mul_left (2*k) hmx,show 0 < k*(2^k)^3 by positivity]
    refine ho.trans (Nat.le_floor ?_)
    rw [le_div_iff₀ hpow]
    push_cast
    refine (mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le hk' (by norm_num : (2/3:ℝ) ≤ 1))
      (by positivity)).trans ?_
    change (k:ℝ)^2/2^k ≤ C/8192 at hsmall
    have h1 := (div_le_iff₀ (by positivity : (0:ℝ)<2^k)).mp hsmall
    have h2 : ((2:ℝ)^k)^4 ≤ n := by exact_mod_cast hlo
    linarith only [mul_le_mul_of_nonneg_right h1 (show (0:ℝ)≤(2^k)^3 by positivity),
      mul_le_mul_of_nonneg_left h2 hc.le]

end ProofComplexity
