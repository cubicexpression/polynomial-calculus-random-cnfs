module

public import ProofComplexity.Clauses
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-! Uniform counting on the indexed sample space of signed clauses. -/

@[expose] public section
namespace ProofComplexity
open scoped Classical

abbrev Support (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

/-- The second component is the subset of variables carrying a negative sign. -/
abbrev Draw (n k : ℕ) := Σ s : Support n k, ↥s.val.powerset

abbrev Sample (n k : ℕ) := Fin (n * 2^k) → Draw n k

variable {n k : ℕ}

def drawClause (x : Draw n k) : Clause (Fin n) :=
  ⟨x.1.val, x.2.val, Finset.mem_powerset.mp x.2.property⟩

/-- Every width-k signed clause has exactly one encoding. -/
def drawEquiv (n k : ℕ) : Draw n k ≃ {c : Clause (Fin n) // c.vars.card = k} where
  toFun x := ⟨drawClause x, x.1.property⟩
  invFun c := ⟨⟨c.val.vars, c.property⟩, ⟨c.val.neg, Finset.mem_powerset.mpr c.val.sub⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_support (n k : ℕ) : Fintype.card (Support n k) = n.choose k := by
  simp [Support]

theorem card_signs (s : Support n k) : Fintype.card ↥s.val.powerset = 2^k := by
  rw [Fintype.card_coe, Finset.card_powerset, s.property]

theorem card_draw (n k : ℕ) : Fintype.card (Draw n k) = n.choose k * 2^k := by
  unfold Draw
  rw [Fintype.card_sigma]
  simp only [card_signs, Finset.sum_const, Finset.card_univ, card_support, smul_eq_mul]

theorem card_sample (n k : ℕ) :
    Fintype.card (Sample n k) = (n.choose k * 2^k)^(n * 2^k) := by
  unfold Sample
  rw [Fintype.card_fun, Fintype.card_fin, card_draw]

/-- Arbitrary events at the indexed draws have product counts. -/
theorem card_iid (P : Fin (n * 2^k) → Draw n k → Prop) :
    Fintype.card {ω : Sample n k // ∀ j, P j (ω j)} =
      ∏ j, Fintype.card {x : Draw n k // P j x} :=
  (Fintype.card_congr (Equiv.subtypePiEquivPi (p := P))).trans Fintype.card_pi

/-- Only the formula discards duplicates. Counts always refer to indexed samples. -/
noncomputable def formula (ω : Sample n k) : Finset (Clause (Fin n)) :=
  Finset.univ.image fun j => drawClause (ω j)

theorem mem_formula {ω : Sample n k} {c : Clause (Fin n)} :
    c ∈ formula ω ↔ ∃ j, drawClause (ω j) = c := by
  simp [formula]

theorem formula_width {ω : Sample n k} {c : Clause (Fin n)} (hc : c ∈ formula ω) :
    c.vars.card = k := by
  obtain ⟨j, rfl⟩ := mem_formula.mp hc
  exact (ω j).1.property

theorem satisfies_formula (ω : Sample n k) (t : Finset (Fin n)) :
    (∀ c ∈ formula ω, t ∩ c.vars ≠ c.neg) ↔
    ∀ j, t ∩ (drawClause (ω j)).vars ≠ (drawClause (ω j)).neg := by
  simp [formula]

/-- Each support has one sign pattern falsified by t. -/
theorem card_falsified (k : ℕ) (t : Finset (Fin n)) :
    Fintype.card {x : Draw n k // t ∩ (drawClause x).vars = (drawClause x).neg} =
      n.choose k := by
  refine (Fintype.card_congr ?_).trans (card_support n k)
  refine ⟨fun x => x.val.1, fun s => ⟨⟨s, ⟨t ∩ s.val,
    Finset.mem_powerset.mpr Finset.inter_subset_right⟩⟩, rfl⟩, ?_, fun _ => rfl⟩
  rintro ⟨⟨s, ⟨v, hv⟩⟩, he⟩
  change t ∩ s.val = v at he
  subst v
  rfl

theorem card_satisfying (k : ℕ) (t : Finset (Fin n)) :
    Fintype.card {ω : Sample n k // ∀ c ∈ formula ω, t ∩ c.vars ≠ c.neg} =
      (n.choose k * (2^k - 1))^(n * 2^k) := by
  let P (x : Draw n k) := t ∩ (drawClause x).vars = (drawClause x).neg
  have h : Fintype.card {x : Draw n k // ¬ P x} = n.choose k * (2^k - 1) := by
    rw [Fintype.card_subtype_compl P, card_draw, Nat.mul_sub, Nat.mul_one]
    rw [show Fintype.card {x : Draw n k // P x} = n.choose k from card_falsified k t]
  let e : {ω : Sample n k // ∀ c ∈ formula ω, t ∩ c.vars ≠ c.neg} ≃
      (Fin (n * 2^k) → {x : Draw n k // ¬ P x}) :=
    (Equiv.subtypeEquivRight (fun ω => satisfies_formula ω t)).trans
      (Equiv.subtypePiEquivPi (p := fun (_ : Fin (n * 2^k)) (x : Draw n k) => ¬ P x))
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, h]

/-- First moment bound on the exceptional samples for unsatisfiability. -/
theorem sat_count_le (n k : ℕ) :
    Fintype.card {ω : Sample n k // Sat (formula ω : Set (Clause (Fin n)))} ≤
      2^n * (n.choose k * (2^k - 1))^(n * 2^k) := by
  let forget : (Σ t : Finset (Fin n), {ω : Sample n k // ∀ c ∈ formula ω, t ∩ c.vars ≠ c.neg}) →
      {ω : Sample n k // Sat (formula ω : Set (Clause (Fin n)))} :=
    fun x => ⟨x.2.val, x.1, x.2.property⟩
  have hs : Function.Surjective forget := by
    rintro ⟨ω, t, ht⟩
    exact ⟨⟨t, ⟨ω, ht⟩⟩, rfl⟩
  apply (Fintype.card_le_of_surjective forget hs).trans_eq
  rw [Fintype.card_sigma]
  simp only [card_satisfying, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin, smul_eq_mul]

end ProofComplexity
