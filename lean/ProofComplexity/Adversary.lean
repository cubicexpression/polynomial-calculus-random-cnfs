module
public import ProofComplexity.Embed
public import ProofComplexity.LocalDescent

/-! Unsatisfiable specialization of the disjoint-padding obstruction. -/
@[expose] public section
namespace ProofComplexity
open Finset
open scoped Classical
universe u
variable {n N k r m D : ℕ}

/-- Support collisions, ignoring both sign patterns. -/
theorem support_collision_count (n k : ℕ) :
    Fintype.card {ω : Sample n k // ¬ Function.Injective (fun i => (ω i).1.val)} ≤
      (n*2^k)^2 * (n.choose k * ((2^k)^2 * (n.choose k * 2^k)^(n*2^k-2))) := by
  refine count_cover (α := Sample n k) ((univ : Finset (Fin (n*2^k))).powersetCard 2)
    (fun I ω => ∃ x : Support n k, ∀ j ∈ I, (ω j).1.val = x.val) ?_ ?_ ?_
  · rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  · intro ω h
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i,j,he,hn⟩ := h
    exact ⟨{i,j}, mem_powersetCard.mpr ⟨subset_univ _, card_pair hn⟩, (ω j).1, by simp [he]⟩
  intro I hi
  refine count_cover (α := Sample n k) (univ : Finset (Support n k))
    (fun x ω => ∀ j ∈ I, (ω j).1.val = x.val) (by rw [card_univ, card_support]) (by simp) ?_
  intro x _
  rw [count_selected (fun y => y.1.val = x.val) I, (mem_powersetCard.mp hi).2]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (signs_le k x.val x.property.le) 2)

/-- Enumerate a family of exactly M different supports as one indexed sample. -/
theorem enumerate_formula (F : Finset (Clause (Fin n)))
    (width : ∀ c ∈ F, c.vars.card = k) (size : F.card = n * 2^k)
    (unique : Set.InjOn Clause.vars (F : Set (Clause (Fin n)))) :
    ∃ ω : Sample n k, formula ω = F ∧ Function.Injective (fun i => (ω i).1.val) := by
  let f := (Fintype.equivFinOfCardEq (by simpa using size :
    Fintype.card ↥F = n * 2^k)).symm
  let ω : Sample n k := fun i =>
    (drawEquiv n k).symm ⟨(f i).val, width _ (f i).property⟩
  have he (i) : drawClause (ω i) = (f i).val := rfl
  refine ⟨ω, ?_, ?_⟩
  · ext c
    rw [mem_formula]
    exact ⟨by rintro ⟨i,rfl⟩; rw [he]; exact (f i).property,
      fun hc => by obtain ⟨i,hi⟩ := f.surjective ⟨c,hc⟩; exact ⟨i, by rw [he,hi]⟩⟩
  · exact fun i j h => f.injective (Subtype.ext (unique (f i).property (f j).property h))

/-- All fields share the same sample. The supply of base and padding clauses,
    including cardinalities and occurrence control, is an explicit hypothesis. -/
theorem unsat_adversary (e : Fin N ↪ Fin n) (B : Set (Clause (Fin N)))
    (P F : Finset (Clause (Fin n))) (Y T : Finset (Fin n))
    (he : (F : Set (Clause (Fin n))) = (embedClause e '' B) ∪ (P : Set (Clause (Fin n))))
    (fresh : Disjoint (univ.map e) Y) (hp : ∀ c ∈ P, c.vars ⊆ Y)
    (pos : ∀ c ∈ P, ∃ i ∈ Y, i ∈ c.vars ∧ i ∉ c.neg)
    (hu : ¬ Sat B) (hard : ∀ (K : Type u) [Field K], ¬ PC (inputs K B) r 1)
    (size : N + Y.card ≤ D+r) (unused : Disjoint T (univ.map e ∪ Y)) (room : D+r ≤ T.card)
    (width : ∀ c ∈ F, c.vars.card = k) (count : F.card = n * 2^k)
    (unique : Set.InjOn Clause.vars (F : Set (Clause (Fin n))))
    (occ : ∀ i, (F.filter fun c => i ∈ c.vars).card ≤ m) (small : 2*k*m < r) :
    ∃ ω : Sample n k, formula ω = F ∧ Function.Injective (fun i => (ω i).1.val) ∧
      ¬ Sat (formula ω : Set (Clause (Fin n))) ∧ IndexedCap (D+r) r ω ∧
      ∀ (K : Type u) [Field K],
        (∀ S : Finset (Fin n), r < S.card →
          confined K ↑(formula ω) S ⊓ sqSpan (ml (Fin n) K) (S.card-r) ≤
            W K ↑(formula ω) (S.card-1)) ∧
        ¬ W K ↑(formula ω) (D+r) ⊓ sqSpan (ml (Fin n) K) D ≤ W K ↑(formula ω) (D+r-1) := by
  obtain ⟨ω, hf, hi⟩ := enumerate_formula F width count unique
  refine ⟨ω, hf, hi, ?_, ?_, ?_⟩
  · rw [hf, he]
    rintro ⟨t, ht⟩
    exact embedded_unsat e hu ⟨t, fun c hc => ht c (Or.inl hc)⟩
  · apply (indexed_cap_iff (fun i j h => hi (congrArg (fun x : Draw n k => x.1.val) h))).mpr
    rw [hf]
    exact fun _ _ => incidence_of_occurrence occ small
  · intro K _
    rw [hf]
    refine ⟨fun _ hs => local_descent K (fun c h => (width c h).le)
      (incidence_of_occurrence occ small) hs, ?_⟩
    rw [he]
    exact (embedded_padded_failure e fresh hp pos hu (hard K) size unused room).2

end ProofComplexity
