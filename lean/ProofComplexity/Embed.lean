module

public import ProofComplexity.Padding

/-! Extending the ambient set of variables in the Round 14 constructions. -/

@[expose] public section
namespace ProofComplexity
open Finset Submodule
universe u
variable {N n : ℕ} {K : Type u} [Field K] {B : Set (Clause (Fin N))}
  {G Y T : Finset (Fin n)} {d D r : ℕ}

def embedClause (e : Fin N ↪ Fin n) (c : Clause (Fin N)) : Clause (Fin n) :=
  ⟨c.vars.map e, c.neg.map e, map_subset_map.mpr c.sub⟩

@[simp] theorem embedClause_width (e : Fin N ↪ Fin n) (c : Clause (Fin N)) :
    (embedClause e c).vars.card = c.vars.card := card_map _

theorem embedClause_support (e : Fin N ↪ Fin n) (c : Clause (Fin N)) :
    (embedClause e c).vars ⊆ univ.map e := map_subset_map.mpr (subset_univ _)

/-- Evaluating at the image of an assignment sets every extra variable to zero. -/
noncomputable def zeroExtras (e : Fin N ↪ Fin n) (K : Type u) [Field K] :
    Cube (Fin n) K →ₐ[K] Cube (Fin N) K :=
  AlgHom.pi fun t => Pi.evalAlgHom K (fun _ => K) (t.map e)

theorem zeroExtras_apply (e : Fin N ↪ Fin n) (f : Cube (Fin n) K) (t : Finset (Fin N)) :
    zeroExtras e K f t = f (t.map e) := rfl

/-- The multiplier either vanishes or pulls back on a support of exactly the same size. -/
theorem zeroExtras_W (e : Fin N ↪ Fin n) {f : Cube (Fin n) K}
    (hf : f ∈ W K (embedClause e '' B) d) : zeroExtras e K f ∈ W K B d := by
  induction hf using span_induction with
  | mem _ h =>
    obtain ⟨_, ⟨c, hc, rfl⟩, A, hd, rfl⟩ := h
    rw [map_mul]
    by_cases hA : A ⊆ univ.map e
    · obtain ⟨a, _, rfl⟩ := subset_map_iff.mp hA
      have hm : zeroExtras e K (mono K (a.map e)) = mono K a := by
        funext t
        simp [zeroExtras_apply, mono_apply, map_subset_map]
      have hp : zeroExtras e K (ml (Fin n) K (poly K (embedClause e c))) =
          ml (Fin N) K (poly K c) := by
        funext t
        simp [zeroExtras_apply, poly_apply, embedClause, ← map_inter]
      rw [hm, hp]
      apply W_row hc
      simpa only [embedClause, ← map_union, card_map] using hd
    · have hz : zeroExtras e K (mono K A) = 0 := by
        funext t
        have h : ¬ A ⊆ t.map e := fun h => hA (h.trans (map_subset_map.mpr (subset_univ _)))
        simp [zeroExtras_apply, mono_apply, h]
      rw [hz, zero_mul]
      exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem embedded_hard (e : Fin N ↪ Fin n) (hard : ¬ PC (inputs K B) d 1) :
    (1 : Cube (Fin n) K) ∉ W K (embedClause e '' B) d := by
  intro h
  exact hard (one_mem_W_to_PC (by simpa using zeroExtras_W e h))

theorem embedded_unsat (e : Fin N ↪ Fin n) (hu : ¬ Sat B) : ¬ Sat (embedClause e '' B) := by
  rintro ⟨t, ht⟩
  apply hu
  refine ⟨univ.filter (fun i => e i ∈ t), ?_⟩
  intro c hc he
  apply ht _ ⟨c, hc, rfl⟩
  change t ∩ c.vars.map e = c.neg.map e
  rw [← he, map_inter]
  ext i
  by_cases hi : i ∈ c.vars.map e
  · obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    simp [mem_map', hj]
  · simp [hi]

def appendGuard (g : Fin n) (c : Clause (Fin n)) : Clause (Fin n) :=
  ⟨insert g c.vars, c.neg, c.sub.trans (subset_insert _ _)⟩

theorem appendGuard_width {g : Fin n} {c : Clause (Fin n)} (h : g ∉ c.vars) :
    (appendGuard g c).vars.card = c.vars.card + 1 := card_insert_of_notMem h

theorem appendGuard_projects {g : Fin n} {c : Clause (Fin n)}
    (hg : g ∈ G) (hd : Disjoint c.vars G) : Projects G (appendGuard g c) c := by
  exact ⟨(insert_sdiff_of_mem _ hg).trans (sdiff_eq_self_of_disjoint hd), rfl⟩

theorem appendGuard_sat {g : Fin n} {c : Clause (Fin n)}
    (hg : g ∈ G) (hd : Disjoint c.vars G) :
    G ∩ (appendGuard g c).vars ≠ (appendGuard g c).neg := by
  intro he
  have hm : g ∈ (appendGuard g c).neg := he ▸ mem_inter.mpr ⟨hg, mem_insert_self _ _⟩
  exact disjoint_left.mp hd (c.sub hm) hg

/-- The index permits different guards on repeated copies of the same clause. -/
theorem embedded_guarded_failure {ι : Type} (e : Fin N ↪ Fin n)
    (base : ι → Clause (Fin N)) (guard : ι → Fin n)
    (fresh : Disjoint (univ.map e) G) (hg : ∀ i, guard i ∈ G)
    (hu : ¬ Sat (Set.range base)) (hard : ¬ PC (inputs K (Set.range base)) (r+G.card) 1)
    (size : N + G.card ≤ D+r) (unused : Disjoint T (univ.map e ∪ G)) (room : D+r ≤ T.card) :
    let F := Set.range fun i => appendGuard (guard i) (embedClause e (base i))
    Sat F ∧ ¬ W K F (D+r) ⊓ sqSpan (ml (Fin n) K) D ≤ W K F (D+r-1) := by
  have hd (i) := fresh.mono_left (embedClause_support e (base i))
  refine ⟨⟨G, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact appendGuard_sat (hg i) (hd i)
  refine guarded_failure_of_static ?_ ?_ ?_ subset_union_right
    (embedded_unsat e hu) (embedded_hard e hard) ?_ unused room
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, appendGuard_projects (hg i) (hd i)⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, appendGuard_projects (hg i) (hd i)⟩
  · rintro _ ⟨i, rfl⟩
    exact insert_subset (mem_union_right _ (hg i))
      ((embedClause_support e _).trans subset_union_left)
  · simpa [card_union_of_disjoint fresh] using size

/-- Disjoint padding preserves the obstruction even when hardness is known
    only in the original N variables. -/
theorem embedded_padded_failure (e : Fin N ↪ Fin n) {P : Set (Clause (Fin n))}
    (fresh : Disjoint (univ.map e) Y) (hp : ∀ c ∈ P, c.vars ⊆ Y)
    (pos : ∀ c ∈ P, ∃ i ∈ Y, i ∈ c.vars ∧ i ∉ c.neg)
    (hu : ¬ Sat B) (hard : ¬ PC (inputs K B) r 1)
    (size : N + Y.card ≤ D+r) (unused : Disjoint T (univ.map e ∪ Y)) (room : D+r ≤ T.card) :
    let F := (embedClause e '' B) ∪ P
    ¬ Sat F ∧ ¬ W K F (D+r) ⊓ sqSpan (ml (Fin n) K) D ≤ W K F (D+r-1) := by
  let F := (embedClause e '' B) ∪ P
  have unsat : ¬ Sat F := by
    rintro ⟨t, ht⟩
    exact embedded_unsat e hu ⟨t, fun c hc => ht c (Or.inl hc)⟩
  have proj : ∀ c ∈ F, ∃ b ∈ F, Projects ∅ c b :=
    fun c hc => ⟨c, hc, by simp [Projects]⟩
  refine ⟨unsat, guarded_failure_of_static proj (fun c hc => ⟨c, hc, by simp [Projects]⟩)
    ?_ (empty_subset _) unsat ?_ ?_ unused room⟩
  · rintro c (⟨b, _, rfl⟩ | hc)
    · exact (embedClause_support e b).trans subset_union_left
    · exact (hp c hc).trans subset_union_right
  · simp only [card_empty, Nat.add_zero]
    intro h
    apply embedded_hard e hard
    have hb : ∀ c ∈ embedClause e '' B, Disjoint c.vars Y := by
      rintro _ ⟨b, _, rfl⟩
      exact fresh.mono_left (embedClause_support e b)
    simpa using strip_padding hb pos h
  · simpa [card_union_of_disjoint fresh] using size

end ProofComplexity
