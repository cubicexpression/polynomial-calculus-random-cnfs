module
public import ProofComplexity.Cube
public import ProofComplexity.PC

@[expose] public section
namespace ProofComplexity
open Submodule
universe u
variable {σ : Type} [DecidableEq σ] {K : Type u} [Field K]

theorem bit_mono (i : σ) (s : Finset σ) :
    bit K i * mono K s = mono K (insert i s) := by
  funext t
  by_cases h : i ∈ t <;> simp [mono_apply, bit, Finset.insert_subset_iff, h]

theorem mono_mem {s : Finset σ} {d : ℕ} (hs : s.card < d) :
    mono K s ∈ sqSpan (ml σ K) d :=
  subset_span ⟨s, hs, by simp [mono]⟩

theorem bit_deg (i : σ) {p : Cube σ K} {d : ℕ} (hp : p ∈ sqSpan (ml σ K) d) :
    bit K i * p ∈ sqSpan (ml σ K) (d+1) := by
  induction hp using span_induction with
  | mem _ h =>
    obtain ⟨s, hs, rfl⟩ := h
    simp only [ml_X]
    rw [← mono, bit_mono]
    exact mono_mem ((Finset.card_insert_le _ _).trans_lt (Nat.succ_lt_succ hs))
  | zero => simp
  | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul _ _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem const_span {p : Cube σ K} (h : p ∈ sqSpan (ml σ K) 1) :
    p ∈ span K {(1 : Cube σ K)} := by
  refine span_le.mpr ?_ h
  rintro _ ⟨s, hs, rfl⟩
  have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
  rw [he, Finset.prod_empty]
  exact subset_span (Set.mem_singleton _)

end ProofComplexity
