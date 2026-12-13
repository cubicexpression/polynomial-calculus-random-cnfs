module
public import ProofComplexity.Points
public import ProofComplexity.Spectator
public import ProofComplexity.Restriction

@[expose] public section
namespace ProofComplexity
open Finset Submodule
universe u
variable {σ : Type} [DecidableEq σ] {K : Type u} [Field K]
  {B F : Set (Clause σ)} {G U : Finset σ} {d : ℕ}

def Projects (G : Finset σ) (c b : Clause σ) : Prop :=
  c.vars \ G = b.vars ∧ c.neg = b.neg

theorem strip_guards (h : ∀ c ∈ F, ∃ b ∈ B, Projects G c b)
    {f : Cube σ K} (hf : f ∈ W K F d) :
    restrictCube K G ∅ f ∈ W K B d := by
  induction hf using span_induction with
  | mem _ hx =>
    obtain ⟨c, hc, A, hd, rfl⟩ := hx
    obtain ⟨b, hb, hv, hn⟩ := h c hc
    have e : restrictCube K G ∅ (ml σ K (poly K c)) = ml σ K (poly K b) := by
      funext t
      have he : (t \ G) ∩ c.vars = t ∩ (c.vars \ G) := by ext; simp; tauto
      simp [restrict_apply, poly_apply, he, hv, hn]
    rw [map_mul, e, restrict_mono]
    split
    · apply W_row hb
      rw [← hv]
      exact (card_le_card (union_subset_union sdiff_subset sdiff_subset)).trans hd
    · simp
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

def guardClause (G : Finset σ) : Clause σ := ⟨G, ∅, empty_subset G⟩

theorem guards_sat (h : ∀ c ∈ F, ∃ i ∈ G, i ∈ c.vars ∧ i ∉ c.neg) : Sat F := by
  refine ⟨G, ?_⟩
  intro c hc he
  obtain ⟨i, hi, hv, hn⟩ := h c hc
  exact hn (he ▸ mem_inter.mpr ⟨hi, hv⟩ : i ∈ c.neg)

/-- Deterministic guarded obstruction, conditional on a hard unsatisfiable base.
    U contains all active variables. T is a pool of unused variables. -/
theorem guarded_failure_of_static {T : Finset σ} {r D : ℕ}
    (proj : ∀ c ∈ F, ∃ b ∈ B, Projects G c b)
    (cover : ∀ b ∈ B, ∃ c ∈ F, Projects G c b)
    (hs : ∀ c ∈ F, c.vars ⊆ U) (hg : G ⊆ U)
    (hu : ¬ Sat B) (hard : (1 : Cube σ K) ∉ W K B (r+G.card))
    (size : U.card ≤ D+r) (unused : Disjoint T U) (room : D+r ≤ T.card) :
    ¬ W K F (D+r) ⊓ sqSpan (ml σ K) D ≤ W K F (D+r-1) := by
  classical
  let f := ml σ K (poly K (guardClause G))
  have hf (t : Finset σ) : f t = if t ∩ G = ∅ then 1 else 0 := poly_apply K _ _
  have top : f ∈ W K F U.card := by
    apply full_W
    · intro t
      rw [hf, hf, inter_assoc, inter_eq_right.mpr hg]
    intro t ht
    have hzero : t ∩ G = ∅ := by by_contra hn; simp [hf, hn] at ht
    have bad : ∃ b ∈ B, t ∩ b.vars = b.neg := by
      by_contra! hn
      exact hu ⟨t, hn⟩
    obtain ⟨b, hb, he⟩ := bad
    obtain ⟨c, hc, hv, hn⟩ := cover b hb
    refine ⟨c, hc, hs c hc, ?_⟩
    rw [hn, ← he, ← hv]
    have hd := disjoint_iff_inter_eq_empty.mpr hzero
    ext i
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2, disjoint_left.mp hd h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
  have low : f ∉ W K F (r+G.card) := by
    intro h
    have he : restrictCube K G ∅ f = 1 := by
      funext t
      have ht : (t \ G) ∩ G = ∅ := by ext; simp
      simp [restrict_apply, hf, ht]
    exact hard (he ▸ strip_guards proj h)
  have ex : ∃ m, f ∈ W K F m := ⟨_, top⟩
  let m := Nat.find ex
  have hm : f ∈ W K F m := Nat.find_spec ex
  have hmU : m ≤ U.card := Nat.find_min' ex top
  have hmpos : r+G.card < m := lt_of_not_ge fun h => low (W_mono h hm)
  have hl : f ∉ W K F (m-1) := Nat.find_min ex (show m-1 < m by omega)
  obtain ⟨A, hA, ha⟩ := exists_subset_card_eq (s := T) (n := D+r-m) (by omega)
  have hav (i : σ) (hi : i ∈ A) := disjoint_left.mp unused (hA hi)
  have hd : f ∈ sqSpan (ml σ K) (G.card+1) :=
    mem_sqSpan _ (by simp) (Nat.lt_succ_of_le (poly_degree K (guardClause G)))
  have hh : f ∈ W K F (m-1+1) := by rwa [Nat.sub_add_cancel (by omega)]
  obtain ⟨hin, hout⟩ := spectator_failure (A := A) (D := D) (r := r)
    (fun i hi => free_poly (c := guardClause G) (fun h => hav i hi (hg h)))
    (fun i hi c hc h => hav i hi (hs c hc h)) hd hh hl (by omega) (by omega)
  exact fun h => hout (h hin)

theorem guarded_failure [Fintype σ] {T : Finset σ} {r D : ℕ}
    (proj : ∀ c ∈ F, ∃ b ∈ B, Projects G c b)
    (cover : ∀ b ∈ B, ∃ c ∈ F, Projects G c b)
    (hs : ∀ c ∈ F, c.vars ⊆ U) (hg : G ⊆ U)
    (hu : ¬ Sat B) (hard : ¬ PC (inputs K B) (r+G.card) 1)
    (size : U.card ≤ D+r) (unused : Disjoint T U) (room : D+r ≤ T.card) :
    ¬ W K F (D+r) ⊓ sqSpan (ml σ K) D ≤ W K F (D+r-1) := by
  exact guarded_failure_of_static proj cover hs hg hu
    (fun h => hard (one_mem_W_to_PC h)) size unused room

end ProofComplexity
