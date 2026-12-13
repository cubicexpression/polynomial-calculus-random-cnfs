module
public import ProofComplexity.Degree
public import ProofComplexity.Clauses

@[expose] public section
namespace ProofComplexity
universe u
variable {σ : Type} [DecidableEq σ] {K : Type u} [Field K]

/-- The coefficient of x_i as a function of the other variables. -/
noncomputable def diff (i : σ) : Cube σ K →ₗ[K] Cube σ K where
  toFun p t := p (insert i t) - p (t.erase i)
  map_add' p q := by funext t; simp [add_sub_add_comm]
  map_smul' a p := by funext t; simp [mul_sub]

def FreeOf (i : σ) (p : Cube σ K) : Prop :=
  ∀ t, p (insert i t) = p t ∧ p (t.erase i) = p t

theorem free_mono {i : σ} {s : Finset σ} (hi : i ∉ s) : FreeOf i (mono K s) := by
  intro t
  have e : s ⊆ insert i t ↔ s ⊆ t := by
    simp only [Finset.subset_iff, Finset.mem_insert]
    grind
  have f : s ⊆ t.erase i ↔ s ⊆ t := by
    simp only [Finset.subset_iff, Finset.mem_erase]
    grind
  simp [mono_apply, e, f]

theorem free_poly {i : σ} {c : Clause σ} (hi : i ∉ c.vars) :
    FreeOf i (ml σ K (poly K c)) := by
  intro t
  have e : insert i t ∩ c.vars = t ∩ c.vars := by ext; simp; grind
  have f : t.erase i ∩ c.vars = t ∩ c.vars := by ext; simp; grind
  simp [poly_apply, e, f]

theorem FreeOf.mul {i : σ} {p q : Cube σ K} (hp : FreeOf i p) (hq : FreeOf i q) :
    FreeOf i (p*q) := by
  intro t
  simp [hp t, hq t]

theorem diff_mul {i : σ} (p : Cube σ K) {q : Cube σ K} (hq : FreeOf i q) :
    diff i (p*q) = diff i p * q := by
  funext t
  simp [diff, hq t, sub_mul]

theorem diff_mono (i : σ) (s : Finset σ) :
    diff i (mono K s) = if i ∈ s then mono K (s.erase i) else 0 := by
  by_cases h : i ∈ s
  · rw [ite_eq_left h, ← Finset.insert_erase h] -- isolate the variable
    rw [← bit_mono, diff_mul _ (free_mono (Finset.notMem_erase _ _))]
    funext t
    simp [diff, bit]
  · funext t
    simp [diff, (free_mono (K := K) h) t, h]

theorem diff_deg (i : σ) {p : Cube σ K} {a : ℕ} (hp : p ∈ sqSpan (ml σ K) (a+1)) :
    diff i p ∈ sqSpan (ml σ K) a := by
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s, hs, rfl⟩ := h
    simp only [ml_X]
    rw [← mono, diff_mono]
    split
    next h => exact mono_mem (by have := Finset.card_erase_add_one h; omega)
    next => simp
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end ProofComplexity
