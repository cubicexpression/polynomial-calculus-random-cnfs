module
public import ProofComplexity.Order

@[expose] public section
namespace ProofComplexity
open Finset
open scoped Classical

variable {σ : Type} [DecidableEq σ]
  {B C H P : Finset (Clause σ)} {T V U Z : Finset σ} {m : ℕ} {a b : ℝ}

/-- All prefix bijections are retained. The last two indices are the actual sum
    of residual widths and the sum of their exponential weights, respectively. -/
inductive Run (B H C : Finset (Clause σ)) (T U V : Finset σ) :
    ℕ → Finset (Clause σ) → Finset σ → ℝ → ℝ → Prop
  | start (h : Matches (fun c => c.vars \ T) C V) : Run B H C T U V 0 C V 0 0
  | step {m P Z a b c v} (old : Run B H C T U V m P Z a b)
      (row : c ∈ B \ P) (fresh : v ∈ U \ Z)
      (matching : Matches (fun c => c.vars \ T) (insert c P) (insert v Z))
      (paid : Paid H (U \ Z) c v) :
      Run B H C T U V (m+1) (insert c P) (insert v Z)
        (a + ((c.vars ∩ (U \ Z)).card : ℝ)) (b + (7/6:ℝ)^(c.vars ∩ (U \ Z)).card)

theorem Run.budget (h : Run B H C T U V m P Z a b) :
    a ≤ 420 * potential H (U \ Z) ∧
    b ≤ 70 * potential H (U \ Z) + (49/36:ℝ)*m := by
  induction h with
  | start =>
    have := (potential_bounds H (U \ V)).1
    simp only [Nat.cast_zero]
    constructor <;> linarith
  | @step m P Z a b c v _ _ _ _ paid ih =>
    have he : U \ insert v Z = (U \ Z).erase v := by ext; simp; tauto
    obtain ⟨h₁,h₂⟩ := paid
    rw [he, Nat.cast_succ]
    constructor <;> linarith

theorem Run.invariants (h : Run B H C T U V m P Z a b) (hc : C ⊆ B) (hv : V ⊆ U) :
    C ⊆ P ∧ P ⊆ B ∧ V ⊆ Z ∧ Z ⊆ U ∧ P.card = C.card + m ∧ Z.card = V.card + m ∧
    Matches (fun c => c.vars \ T) P Z := by
  induction h with
  | start hm => exact ⟨Subset.refl _,hc,Subset.refl _,hv,rfl,rfl,hm⟩
  | @step m P Z a b c v _ row fresh hm _ ih =>
    obtain ⟨hc',hp,hv',hz,hp',hz',_⟩ := ih
    obtain ⟨hb,hn⟩ := mem_sdiff.mp row
    obtain ⟨hu,hnu⟩ := mem_sdiff.mp fresh
    exact ⟨hc'.trans (subset_insert _ _),insert_subset_iff.mpr ⟨hb,hp⟩,
      hv'.trans (subset_insert _ _),insert_subset_iff.mpr ⟨hu,hz⟩,
      by rw [card_insert_of_notMem hn,hp',Nat.add_assoc],
      by rw [card_insert_of_notMem hnu,hz',Nat.add_assoc],hm⟩

/-- A run of any feasible length exists, also from a rematched prefix.
    Restarting uses H = B minus C and does not charge the older rows again. -/
theorem extend_run [Fintype σ] (lean : ¬ Removable B T)
    (hu : U = B.biUnion (fun c => c.vars \ T))
    (hc : C ⊆ B) (hv : V ⊆ U) (hm : Matches (fun c => c.vars \ T) C V)
    (hh : B \ C ⊆ H) (enough : V.card + m ≤ U.card) :
    ∃ P Z a b, Run B H C T U V m P Z a b := by
  induction m with
  | zero => exact ⟨_,_,_,_,Run.start hm⟩
  | succ m ih =>
    obtain ⟨P,Z,a,b,h⟩ := ih (by omega)
    obtain ⟨hC,hP,_,hZ,_,hz,hmatch⟩ := h.invariants hc hv
    have more : (U \ Z).Nonempty :=
      card_pos.mp (by rw [card_sdiff_of_subset hZ]; omega)
    obtain ⟨c,hr,v,hv',hm',hp⟩ := order_step lean hu hP hZ hmatch
      ((sdiff_subset_sdiff (Subset.refl _) hC).trans hh) more
    exact ⟨_,_,_,_,h.step hr hv' hm' hp⟩

end ProofComplexity
