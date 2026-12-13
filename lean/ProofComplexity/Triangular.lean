module
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.LinearAlgebra.Projection

@[expose] public section
namespace ProofComplexity
open Submodule

universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] {ι : Type}
variable (U : ℕ → Submodule K V) (c : ℕ → V →ₗ[K] K)
  (I : Set ι → Submodule K V) (G : Set (Set ι))

/-- A monic ideal row with leading position n, numbered from zero. -/
def Pivot (A : Set ι) (n : ℕ) (p : V) : Prop :=
  p ∈ I A ∧ p ∈ U (n+1) ∧ c n p = 1

/-- The returned family is contained in this particular union. -/
def Returns (N : ℕ) : Prop :=
  ∀ n < N, ∀ A ∈ G, ∀ B ∈ G, ∀ p, Pivot U c I (A ∪ B) n p →
    ∃ E ∈ G, E ⊆ A ∪ B ∧ ∃ q, Pivot U c I E n q

def Rows (m : ℕ) : Submodule K V :=
  span K {p | p ∈ U m ∧ ∃ A ∈ G, p ∈ I A}

/-- Eliminate one coordinate at a time. The second invariant retains the
    degree of every correction, even at a smaller cutoff than the final one. -/
theorem triangular (hu : Monotone U) (h0 : U 0 = ⊥)
    (step : ∀ n p, p ∈ U (n+1) → (p ∈ U n ↔ c n p = 0))
    (hi : Monotone I) (N : ℕ) (ret : Returns U c I G N) :
    ∃ R : V →ₗ[K] V,
      (∀ A ∈ G, ∀ B ∈ G, ∀ p ∈ I (A ∪ B), p ∈ U N → R p = 0) ∧
      ∀ m p, p ∈ U m → p - R p ∈ Rows U I G m := by
  induction N with
  | zero =>
    refine ⟨LinearMap.id, ?_, fun m p _ => by simp⟩
    intro A _ B _ p _ hp
    simpa [h0] using hp
  | succ n ih =>
    obtain ⟨R, kill, corr⟩ := ih fun i h => ret i (Nat.lt_succ_of_lt h)
    have normalize (A : Set ι) (p : V) (ha : p ∈ I A) (hp : p ∈ U (n+1))
        (hz : c n p ≠ 0) : Pivot U c I A n ((c n p)⁻¹ • p) :=
      ⟨(I A).smul_mem _ ha, (U _).smul_mem _ hp, by simp [hz]⟩
    by_cases h : ∃ E ∈ G, ∃ r, Pivot U c I E n r
    · obtain ⟨E, hE, r, hr, hrU, hrc⟩ := h
      have equal (A B : Set ι) (hA : A ∈ G) (hB : B ∈ G)
          (p q : V) (hp : Pivot U c I (A ∪ B) n p) (hq : Pivot U c I (A ∪ B) n q) :
          R p = R q := by
        rw [← sub_eq_zero, ← map_sub]
        apply kill A hA B hB _ ((I _).sub_mem hp.1 hq.1)
        exact (step _ _ ((U _).sub_mem hp.2.1 hq.2.1)).mpr
          (by rw [map_sub, hp.2.2, hq.2.2, sub_self])
      refine ⟨R - (c n).smulRight (R r), ?_, ?_⟩
      · intro A hA B hB p ha hp
        rw [LinearMap.sub_apply, LinearMap.smulRight_apply, sub_eq_zero]
        by_cases hz : c n p = 0
        · rw [hz, zero_smul]
          exact kill A hA B hB p ha ((step n p hp).mpr hz)
        have hrow := normalize _ _ ha hp hz
        obtain ⟨T, hT, ht, q, hq⟩ := ret n (Nat.lt_succ_self n) A hA B hB _ hrow
        have hfirst := equal A B hA hB _ q hrow ⟨hi ht hq.1, hq.2⟩
        have hsecond := equal T E hT hE q r
          ⟨hi Set.subset_union_left hq.1, hq.2⟩
          ⟨hi Set.subset_union_right hr, hrU, hrc⟩
        rw [← hsecond, ← hfirst, map_smul, smul_inv_smul₀ hz]
      · intro m p hp
        rw [LinearMap.sub_apply, LinearMap.smulRight_apply, sub_sub_eq_add_sub,
          add_sub_right_comm]
        apply (Rows U I G m).add_mem (corr m p hp)
        by_cases hm : m ≤ n
        · have hz := (step _ _ (hu (Nat.le_succ n) (hu hm hp))).mp (hu hm hp)
          simp [hz]
        have hmem := hu (Nat.lt_of_not_ge hm) hrU
        have hrm : r ∈ Rows U I G m := subset_span ⟨hmem, E, hE, hr⟩
        have hd := (Rows U I G m).sub_mem hrm (corr m r hmem)
        rw [sub_sub_cancel] at hd
        exact (Rows U I G m).smul_mem _ hd
    · refine ⟨R, ?_, corr⟩
      intro A hA B hB p ha hp
      apply kill A hA B hB p ha
      apply (step n p hp).mpr
      by_contra hz
      obtain ⟨T, hT, _, hq⟩ :=
        ret n (Nat.lt_succ_self n) A hA B hB _ (normalize _ _ ha hp hz)
      exact h ⟨T, hT, hq⟩

end ProofComplexity
