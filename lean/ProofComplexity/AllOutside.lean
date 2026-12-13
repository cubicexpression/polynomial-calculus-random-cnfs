module
public import ProofComplexity.Batches

/-! The single common outside set in the review of Round 9. -/
@[expose] public section
namespace ProofComplexity.Records
open Finset
open scoped Classical

variable {n k L d t h : ℕ} {B : Finset (Clause (Fin n))} {T : Finset (Fin n)}
  {ω : Sample n k}

/-- Running to exhaustion uses one distinct clause for each outside variable. -/
theorem outside_card_le (lean : ¬ Removable B T) : (outside B T).card ≤ B.card := by
  obtain ⟨P, Z, a, b, run⟩ := extend_run (U := outside B T) (H := B)
    (m := (outside B T).card) lean rfl (empty_subset _) (empty_subset _)
    (Matches.empty _) sdiff_subset (by simp)
  obtain ⟨_, hp, _, _, he, _, _⟩ := run.invariants (empty_subset _) (empty_subset _)
  simpa [he] using card_le_card hp

/-- Pad the outside variables to exactly 2L. No disjointness between the
    padded set and the individual allowances is required. -/
theorem lean_medium_all_outside (hn : 0 < n) (hh : 0 < h) (ht : t ≤ L)
    (room : d+t ≤ n) (hL : 2*L ≤ n) (bad : LeanMedium (formula ω) L d) :
    ∃ u ∈ initial n k L d t h, ∃ P ∈ (univ : Finset (Fin n)).powersetCard (2*L),
      ω ∈ rowSamples u.1 (fun _ => P) u.2 := by
  obtain ⟨B, _, _, hb, T, hd, lean, idx, pos, a, e, V, r⟩ :=
    lean_medium_records hn hh ht room bad
  obtain ⟨P, hP, hu, hc⟩ := exists_subsuperset_card_eq (subset_univ (outside B T))
    ((outside_card_le lean).trans hb) (by simpa using hL)
  refine ⟨(V,e), mem_initial.mpr ⟨ω, B, T, idx, pos, a, hd, r⟩, P,
    mem_powersetCard.mpr ⟨hu, hc⟩, r.sample _ ?_⟩
  intro j hj x hx
  rw [r.pool j hj] at hx
  obtain ⟨hv, hn⟩ := mem_sdiff.mp hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hj
  exact hP (mem_biUnion.mpr ⟨_, r.ordered.rows i,
    mem_sdiff.mpr ⟨hv, fun h => hn (mem_union_left _ h)⟩⟩)

end ProofComplexity.Records
