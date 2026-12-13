module

public import ProofComplexity.Adversary

/-! Assemble the unguarded base and the positive padding on disjoint blocks. -/
@[expose] public section
namespace ProofComplexity
open Finset
open scoped Classical
universe u
variable {n N Y k r D q : ℕ}

/-- Embedding the support preserves its multiplicities. The signs can be chosen
    independently of that count, so this applies to both blocks. -/
private theorem block_data (e : Fin N ↪ Fin n) (s : Fin q → Draw N k)
    (f : Fin q → Clause (Fin n)) (hf : ∀ i, (f i).vars = (s i).1.val.map e)
    (hi : Function.Injective (fun i => (s i).1.val))
    (ho : ∀ x : Fin N, (univ.filter fun i => x ∈ (s i).1.val).card ≤ 128*k*2^k) :
    let F := univ.image f
    F.card = q ∧ Set.InjOn Clause.vars (F : Set (Clause (Fin n))) ∧
      (∀ c ∈ F, c.vars.card = k ∧ c.vars ⊆ univ.map e) ∧
      ∀ x, (F.filter fun c => x ∈ c.vars).card ≤ 128*k*2^k := by
  intro F
  have inj (i j) (h : (f i).vars = (f j).vars) : i = j := by
    rw [hf, hf] at h
    exact hi (map_injective e h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show F = univ.image f from rfl,
      card_image_of_injective _ (fun i j h => inj i j (congrArg Clause.vars h)),
      card_univ, Fintype.card_fin]
  · intro c hc d hd h
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    obtain ⟨j, _, rfl⟩ := mem_image.mp hd
    exact congrArg f (inj _ _ h)
  · intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    rw [hf, card_map]
    exact ⟨(s i).1.property, map_subset_map.mpr (subset_univ _)⟩
  · intro x
    unfold F
    rw [filter_image]
    apply card_image_le.trans
    by_cases hx : x ∈ univ.map e
    · obtain ⟨y, _, rfl⟩ := mem_map.mp hx
      simpa only [hf, mem_map'] using ho y
    · have he : ∀ i, x ∉ (f i).vars := by
        intro i h
        rw [hf] at h
        exact hx (map_subset_map.mpr (subset_univ _) h)
      simp [he]

/-- Without guards the core is still unsatisfiable. The padding uses exactly
    the remaining positions and its signs are all positive. -/
theorem assemble_adversary (base : Sample N k) (pads : Fin ((n-N)*2^k) → Draw Y k)
    (hk : 0 < k) (hn : N ≤ n) (size : N+Y ≤ D+r) (room : N+Y+(D+r) ≤ n)
    (hu : ¬ Sat (formula base : Set (Clause (Fin N))))
    (hard : ∀ (K : Type u) [Field K], ¬ PC (inputs K (formula base : Set (Clause (Fin N)))) r 1)
    (ub : Function.Injective (fun i => (base i).1.val))
    (ob : ∀ x : Fin N, (univ.filter fun i => x ∈ (base i).1.val).card ≤ 128*k*2^k)
    (up : Function.Injective (fun i => (pads i).1.val))
    (op : ∀ x : Fin Y, (univ.filter fun i => x ∈ (pads i).1.val).card ≤ 128*k*2^k)
    (small : 2*k*(256*k*2^k) < r) :
    ∃ ω : Sample n k, Function.Injective (fun i => (ω i).1.val) ∧
      (∀ i, ((formula ω).filter fun c => i ∈ c.vars).card ≤ 256*k*2^k) ∧
      ¬ Sat (formula ω : Set (Clause (Fin n))) ∧ IndexedCap (D+r) r ω ∧
      ∀ (K : Type u) [Field K],
        (∀ S : Finset (Fin n), r < S.card →
          confined K ↑(formula ω) S ⊓ sqSpan (ml (Fin n) K) (S.card-r) ≤
            W K ↑(formula ω) (S.card-1)) ∧
        ¬ W K ↑(formula ω) (D+r) ⊓ sqSpan (ml (Fin n) K) D ≤ W K ↑(formula ω) (D+r-1) := by
  let e : Fin N ↪ Fin n := ⟨fun i => ⟨i.val, by omega⟩, by
    intro i j h
    exact Fin.ext (congrArg (@Fin.val n) h)⟩
  let p : Fin Y ↪ Fin n := ⟨fun i => ⟨N+i.val, by omega⟩, by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val n) h))⟩
  let U := univ.map e
  let V := univ.map p
  have fresh : Disjoint U V := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    obtain ⟨j, _, he⟩ := mem_map.mp hy
    have he' : N+j.val = i.val := congrArg (@Fin.val n) he
    omega
  let f (i) := embedClause e (drawClause (base i))
  let g (i) : Clause (Fin n) := ⟨(pads i).1.val.map p, ∅, empty_subset _⟩
  let B := univ.image f
  let P := univ.image g
  let F := B ∪ P
  obtain ⟨bc,bu,bw,bo⟩ := block_data e base f (fun _ => rfl) ub ob
  obtain ⟨pc,pu,pw,po⟩ := block_data p pads g (fun _ => rfl) up op
  have separate {c d : Clause (Fin n)} (hc : c ∈ B) (hd : d ∈ P) : c.vars ≠ d.vars := by
    intro he
    obtain ⟨x,hx⟩ := card_pos.mp ((bw c hc).1.symm ▸ hk : 0 < c.vars.card)
    exact disjoint_left.mp fresh ((bw c hc).2 hx) ((pw d hd).2 (he ▸ hx))
  have count : F.card = n*2^k := by
    have disj : Disjoint B P := disjoint_left.mpr (fun _ hc hd => separate hc hd rfl)
    unfold F B P at *
    rw [card_union_of_disjoint disj, bc, pc, ← Nat.add_mul, Nat.add_sub_of_le hn]
  have unique : Set.InjOn Clause.vars (F : Set (Clause (Fin n))) := by
    intro c hc d hd he
    rcases mem_union.mp hc with hc | hc <;> rcases mem_union.mp hd with hd | hd
    · exact bu hc hd he
    · exact (separate hc hd he).elim
    · exact (separate hd hc he.symm).elim
    · exact pu hc hd he
  have occ (x) : (F.filter fun c => x ∈ c.vars).card ≤ 256*k*2^k := by
    rw [show F = B ∪ P from rfl, filter_union]
    exact (card_union_le _ _).trans ((Nat.add_le_add (bo x) (po x)).trans_eq (by ring))
  have he : (F : Set (Clause (Fin n))) =
      (embedClause e '' (formula base : Set (Clause (Fin N)))) ∪ (P : Set (Clause (Fin n))) := by
    rw [coe_union, ← coe_image, formula, image_image]
    rfl
  have pos (c) (hc : c ∈ P) : ∃ i ∈ V, i ∈ c.vars ∧ i ∉ c.neg := by
    obtain ⟨x,hx⟩ := card_pos.mp ((pw c hc).1.symm ▸ hk : 0 < c.vars.card)
    refine ⟨x,(pw c hc).2 hx,hx,?_⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    exact notMem_empty _
  have width (c) (hc : c ∈ F) : c.vars.card = k :=
    (mem_union.mp hc).elim (fun h => (bw c h).1) (fun h => (pw c h).1)
  have avail : D+r ≤ (univ \ (U ∪ V)).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint fresh]
    simp only [U,V,card_map,card_univ,Fintype.card_fin]
    omega
  obtain ⟨ω,hf,hi,hrest⟩ := unsat_adversary e (formula base) P F V (univ \ (U ∪ V))
    he fresh (fun c hc => (pw c hc).2) pos hu hard (by simpa [V] using size)
    sdiff_disjoint avail width count unique occ small
  exact ⟨ω,hi,by rw [hf]; exact occ,hrest⟩

end ProofComplexity
