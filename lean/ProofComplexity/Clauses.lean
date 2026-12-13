module

public import ProofComplexity.Cube
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Maps

/-! Signed clauses, their falsification polynomials and ideals as in Conneryd §2.1. -/

@[expose] public section

namespace ProofComplexity
open MvPolynomial

universe u

/-- Each variable occurs at most once. The negative literals are indexed by `neg`. -/
structure Clause (σ : Type) where
  vars : Finset σ
  neg : Finset σ
  sub : neg ⊆ vars

variable {σ : Type} [DecidableEq σ] {K : Type u} [Field K] {F G : Set (Clause σ)}

noncomputable def poly (K : Type u) [Field K] (c : Clause σ) : MvPolynomial σ K :=
  ∏ i ∈ c.vars, if i ∈ c.neg then X i else 1 - X i

noncomputable def inputs (K : Type u) [Field K] (F : Set (Clause σ)) : Set (MvPolynomial σ K) :=
  poly K '' F

def Sat (F : Set (Clause σ)) : Prop :=
  ∃ t : Finset σ, ∀ c ∈ F, t ∩ c.vars ≠ c.neg

theorem poly_degree (K : Type u) [Field K] (c : Clause σ) :
    (poly K c).totalDegree ≤ c.vars.card := by
  unfold poly
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ c.vars, 1 := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (totalDegree_X i).le
      · exact (totalDegree_sub _ _).trans (by simp)
    _ = _ := by simp

theorem poly_apply (K : Type u) [Field K] (c : Clause σ) (t : Finset σ) :
    ml σ K (poly K c) t = if t ∩ c.vars = c.neg then 1 else 0 := by
  rw [poly, map_prod, Finset.prod_apply]
  split
  next h =>
    apply Finset.prod_eq_one
    intro i hi
    by_cases ht : i ∈ t <;> simp [← h, ht, hi, bit]
  next h =>
    by_contra hn
    apply h
    ext i
    by_cases hi : i ∈ c.vars
    · have hz := Finset.prod_ne_zero_iff.mp hn i hi
      by_cases ht : i ∈ t <;> by_cases hg : i ∈ c.neg <;> simp_all [bit]
    · have hg : i ∉ c.neg := fun hg => hi (c.sub hg)
      simp [hi, hg]

/-- The ideal generated in the Boolean cube, viewed as a vector subspace. -/
noncomputable def J (K : Type u) [Field K] (F : Set (Clause σ)) : Submodule K (Cube σ K) :=
  (Ideal.span ((ml σ K) '' inputs K F)).restrictScalars K

theorem J_mono (K : Type u) [Field K] (h : F ⊆ G) : J K F ≤ J K G :=
  Ideal.span_mono (Set.image_mono (Set.image_mono h))

theorem J_mul (x : Cube σ K) {p} (hp : p ∈ J K F) : x * p ∈ J K F :=
  Ideal.mul_mem_left _ x hp

theorem poly_mem {c} (hc : c ∈ F) : ml σ K (poly K c) ∈ J K F :=
  Ideal.subset_span ⟨poly K c, ⟨c, hc, rfl⟩, rfl⟩

theorem sat_one (K : Type u) [Field K] (hs : Sat F) : (1 : Cube σ K) ∉ J K F := by
  obtain ⟨t, ht⟩ := hs
  have h : Ideal.span ((ml σ K) '' inputs K F) ≤ RingHom.ker (Pi.evalRingHom (fun _ => K) t) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    apply RingHom.mem_ker.mpr
    exact (poly_apply K c t).trans (ite_eq_right (ht c hc))
  intro h1
  exact one_ne_zero (RingHom.mem_ker.mp (h h1))

end ProofComplexity
