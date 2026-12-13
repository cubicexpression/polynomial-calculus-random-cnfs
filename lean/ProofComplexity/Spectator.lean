module
public import ProofComplexity.Static
public import ProofComplexity.Difference

@[expose] public section
namespace ProofComplexity
open Submodule Finset
universe u
variable {σ : Type} [DecidableEq σ] {K : Type u} [Field K]
  {F : Set (Clause σ)} {d : ℕ} {f : Cube σ K} {A : Finset σ}

/-- The entire old row space is included, irrespective of the degree of its sum. -/
theorem diff_W (i : σ) (hi : ∀ c ∈ F, i ∉ c.vars) (h : f ∈ W K F (d+1)) :
    diff i f ∈ W K F d := by
  induction h using span_induction with
  | mem _ h =>
    obtain ⟨c, hc, s, hs, rfl⟩ := h
    rw [diff_mul _ (free_poly (hi c hc)), diff_mono]
    split
    next he =>
      apply W_row hc
      have e : s.erase i ∪ c.vars = (s ∪ c.vars).erase i := by
        ext j
        simp only [mem_union, mem_erase]
        have := hi c hc
        grind
      rw [e]
      have := card_erase_add_one (mem_union_left c.vars he)
      omega
    next => simp
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem mono_W (A : Finset σ) (h : f ∈ W K F d) :
    mono K A * f ∈ W K F (d+A.card) := by
  induction A using Finset.induction_on with
  | empty => simpa [mono]
  | insert i s hi ih =>
    rw [← bit_mono, mul_assoc, card_insert_of_notMem hi, ← Nat.add_assoc]
    exact W_bit i ih

theorem mono_deg (A : Finset σ) (h : f ∈ sqSpan (ml σ K) d) :
    mono K A * f ∈ sqSpan (ml σ K) (d+A.card) := by
  induction A using Finset.induction_on with
  | empty => simpa [mono]
  | insert i s hi ih =>
    rw [← bit_mono, mul_assoc, card_insert_of_notMem hi, ← Nat.add_assoc]
    exact bit_deg i ih

theorem spectator_iff (hf : ∀ i ∈ A, FreeOf i f)
    (hF : ∀ i ∈ A, ∀ c ∈ F, i ∉ c.vars) :
    mono K A * f ∈ W K F (d + A.card) ↔ f ∈ W K F d := by
  refine ⟨?_, mono_W A⟩
  induction A using Finset.induction_on with
  | empty => simp [mono]
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi, ← Nat.add_assoc]
    intro hp
    have hd := diff_W i (hF i (mem_insert_self _ _)) hp
    rw [diff_mul _ (hf _ (mem_insert_self _ _)), diff_mono,
      ite_eq_left (mem_insert_self _ _), erase_insert hi] at hd
    exact ih (fun j hj => hf j (mem_insert_of_mem hj))
      (fun j hj => hF j (mem_insert_of_mem hj)) hd

/-- Padding an exact positive static level to the prescribed top level. -/
theorem spectator_failure {a s D r : ℕ}
    (hf : ∀ i ∈ A, FreeOf i f) (hF : ∀ i ∈ A, ∀ c ∈ F, i ∉ c.vars)
    (hdeg : f ∈ sqSpan (ml σ K) (a+1)) (hin : f ∈ W K F (s+1))
    (hout : f ∉ W K F s) (gap : r+a < s+1) (pad : s+1+A.card = D+r) :
    mono K A * f ∈ W K F (D+r) ⊓ sqSpan (ml σ K) D ∧
      mono K A * f ∉ W K F (D+r-1) := by
  refine ⟨⟨pad ▸ mono_W A hin, ?_⟩, ?_⟩
  · have h := mono_deg A hdeg
    apply Submodule.span_mono _ h
    rintro q ⟨t, ht, hq⟩
    exact ⟨t, by omega, hq⟩
  · rw [show D+r-1 = s+A.card by omega, spectator_iff hf hF]
    exact hout

end ProofComplexity
