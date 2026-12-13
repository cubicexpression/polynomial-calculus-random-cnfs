module
public import ProofComplexity.Partition

@[expose] public section
namespace ProofComplexity
open Finset
universe u
variable {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type u} [Field K]
  {B F : Finset (Clause σ)} {S T : Finset σ}

/-- A partial assignment outside T satisfies every clause it touches
    and touches at least one clause. -/
def Removable (B : Finset (Clause σ)) (T : Finset σ) : Prop :=
  ∃ A t : Finset σ, Disjoint T A ∧ (∃ c ∈ B, ¬ Disjoint c.vars A) ∧
    ∀ c ∈ B, ¬ Disjoint c.vars A → ∃ i ∈ c.vars, i ∈ A ∧ ¬ (i ∈ t ↔ i ∈ c.neg)

theorem minimal_lean (h : MinimalWitness K B S) (hT : S ⊆ T) : ¬ Removable B T := by
  classical
  rintro ⟨A, t, hA, ⟨c, hc, htouch⟩, hsat⟩
  let E := B.filter fun b => Disjoint b.vars A
  have he : E ⊂ B := ⟨filter_subset _ _, fun hsub => htouch (mem_filter.mp (hsub hc)).2⟩
  obtain ⟨⟨p, hp⟩, hmin⟩ := h
  apply hmin E he
  refine ⟨restrictCube K A t p, restrict_pivot (hA.mono_left hT)
    (fun b hb => (mem_filter.mp hb).2) ?_ hp⟩
  exact fun b hb => hsat b hb.1 (fun hd => hb.2 (mem_filter.mpr ⟨hb.1, hd⟩))

/-- A field-independent bad event. Padding to exact size is allowed. -/
def LeanMedium (F : Finset (Clause σ)) (L d : ℕ) : Prop :=
  ∃ B ⊆ F, L < B.card ∧ B.card ≤ 2*L ∧
    ∃ T : Finset σ, T.card = d ∧ ¬ Removable B T

def HallBad (F : Finset (Clause σ)) (L : ℕ) : Prop :=
  ∃ B ⊆ F, B.card ≤ L ∧ (B.biUnion Clause.vars).card < B.card

theorem no_lean_no_refutation (K : Type u) [Field K] {L d : ℕ}
    (hL : 1 ≤ L) (hd : d ≤ Fintype.card σ)
    (hh : ¬ HallBad F L) (hm : ¬ LeanMedium F L d) :
    ¬ PC (inputs K (F : Set (Clause σ))) d 1 := by
  apply no_medium_no_refutation hL
  · intro B hb hsize
    apply sat_of_hall
    intro A ha
    exact le_of_not_gt (fun h => hh ⟨A, ha.trans hb, (card_le_card ha).trans hsize, h⟩)
  intro B hb hl hu S hs h
  obtain ⟨T, hst, _, ht⟩ := exists_subsuperset_card_eq (subset_univ S) hs
    (by simpa using hd)
  exact hm ⟨B, hb, hl, hu, T, ht, minimal_lean h hst⟩

end ProofComplexity
