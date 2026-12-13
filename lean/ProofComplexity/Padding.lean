module
public import ProofComplexity.Guard

@[expose] public section
namespace ProofComplexity
open Finset Submodule
universe u
variable {σ : Type} [DecidableEq σ] {K : Type u} [Field K]
  {B P : Set (Clause σ)} {Y U T : Finset σ} {d : ℕ}

/-- Assigning every variable of the disjoint padding block true kills all its rows. -/
theorem strip_padding (hb : ∀ c ∈ B, Disjoint c.vars Y)
    (hp : ∀ c ∈ P, ∃ i ∈ Y, i ∈ c.vars ∧ i ∉ c.neg)
    {f : Cube σ K} (hf : f ∈ W K (B ∪ P) d) :
    restrictCube K Y Y f ∈ W K B d := by
  induction hf using span_induction with
  | mem _ hx =>
    obtain ⟨c, hc, A, hd, rfl⟩ := hx
    rw [map_mul]
    rcases hc with h | h
    · have e : restrictCube K Y Y (ml σ K (poly K c)) = ml σ K (poly K c) := by
        funext t
        have eq : ((t \ Y) ∪ (Y ∩ Y)) ∩ c.vars = t ∩ c.vars := by
          ext i
          by_cases hi : i ∈ c.vars
          · simp [hi, disjoint_left.mp (hb c h) hi]
          · simp [hi]
        rw [restrict_apply, poly_apply, eq, poly_apply]
      rw [e, restrict_mono, ite_eq_left inter_subset_right]
      exact W_row h ((card_le_card (union_subset_union sdiff_subset (Subset.refl _))).trans hd)
    · obtain ⟨i, hi, hv, hn⟩ := hp c h
      have e : restrictCube K Y Y (ml σ K (poly K c)) = 0 := by
        funext t
        have ne : ((t \ Y) ∪ (Y ∩ Y)) ∩ c.vars ≠ c.neg := by
          intro he
          rw [← he] at hn
          exact hn (by simp [hi, hv])
        rw [restrict_apply, poly_apply, ite_eq_right ne]
        rfl
      simp [e]
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- Empty-guard specialization. A padding block can bring the number of draws
    to the required total. No occurrence or randomness hypothesis is used here. -/
theorem padded_failure [Fintype σ] {r D : ℕ}
    (hb : ∀ c ∈ B, Disjoint c.vars Y)
    (hp : ∀ c ∈ P, ∃ i ∈ Y, i ∈ c.vars ∧ i ∉ c.neg)
    (hs : ∀ c ∈ B ∪ P, c.vars ⊆ U)
    (hu : ¬ Sat B) (hard : ¬ PC (inputs K B) r 1)
    (size : U.card ≤ D+r) (unused : Disjoint T U) (room : D+r ≤ T.card) :
    (¬ Sat (B ∪ P)) ∧ ¬ W K (B ∪ P) (D+r) ⊓ sqSpan (ml σ K) D ≤ W K (B ∪ P) (D+r-1) := by
  have unsat : ¬ Sat (B ∪ P) := by
    rintro ⟨t, ht⟩
    exact hu ⟨t, fun c hc => ht c (Or.inl hc)⟩
  have proj : ∀ c ∈ B ∪ P, ∃ b ∈ B ∪ P, Projects ∅ c b :=
    fun c hc => ⟨c, hc, by simp [Projects]⟩
  refine ⟨unsat, guarded_failure_of_static proj (fun c hc => ⟨c, hc, by simp [Projects]⟩) hs (empty_subset _) unsat ?_
    size unused room⟩
  simp only [card_empty, Nat.add_zero]
  intro h
  exact hard (one_mem_W_to_PC (by simpa using strip_padding hb hp h))

end ProofComplexity
