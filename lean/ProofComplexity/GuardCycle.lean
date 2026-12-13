module

public import ProofComplexity.Embed
public import ProofComplexity.Sampling

/-! The indexed cyclic guarded family of Round 14. Repeated supports are allowed. -/
@[expose] public section
namespace ProofComplexity
open Finset
open scoped Classical
universe u
variable {p q m n N g w r D : ℕ}

private def cycleAt (hp : 0 < p) (j : Fin q) : Fin p :=
  ⟨j.val % p, Nat.mod_lt _ hp⟩

/-- The quotient and cyclic position together recover the original draw. -/
private theorem cycle_count (hp : 0 < p) (hq : q ≤ m*p) (P : Fin p → Prop) [DecidablePred P] :
    (univ.filter fun j : Fin q => P (cycleAt hp j)).card ≤ m*(univ.filter P).card := by
  let f (j : Fin q) := (j.val/p, cycleAt hp j)
  have hi : Function.Injective f := by
    intro i j h
    have ha : i.val/p = j.val/p := congrArg Prod.fst h
    have hb : i.val%p = j.val%p := congrArg (@Fin.val p) (congrArg Prod.snd h)
    apply Fin.ext
    calc
      _ = i.val%p + p*(i.val/p) := (Nat.mod_add_div _ _).symm
      _ = j.val%p + p*(j.val/p) := by rw [ha,hb]
      _ = _ := Nat.mod_add_div _ _
  rw [← card_range m, ← card_product]
  refine card_le_card_of_injOn f ?_ hi.injOn
  intro j hj
  exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr (j.isLt.trans_le hq)),
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩⟩

/-- Cycle the base draws and the guards separately. The base is unsatisfiable,
    while setting every guard true satisfies the resulting indexed formula. -/
theorem cyclic_guard (base : Sample N w) (hN : 0 < N) (hg : 0 < g) (hn : n ≤ 4*N)
    (hsq : n ≤ g^2) (size : N+g ≤ D+r) (room : N+g+(D+r) ≤ n)
    (hu : ¬ Sat (formula base : Set (Clause (Fin N))))
    (hard : ∀ (K : Type u) [Field K], ¬ PC (inputs K (formula base : Set (Clause (Fin N)))) (r+g) 1)
    (ob : ∀ x : Fin N, (univ.filter fun i => x ∈ (base i).1.val).card ≤ 128*w*2^w) :
    ∃ ω : Sample n (w+1), Sat (formula ω : Set (Clause (Fin n))) ∧
      (∀ i, (univ.filter fun j => i ∈ (ω j).1.val).card ≤ 1024*w*2^w+g*2^(w+1)) ∧
      ∀ (K : Type u) [Field K],
        ¬ W K ↑(formula ω) (D+r) ⊓ sqSpan (ml (Fin n) K) D ≤ W K ↑(formula ω) (D+r-1) := by
  let e : Fin N ↪ Fin n := ⟨fun i => ⟨i.val, by omega⟩, by
    intro i j h
    exact Fin.ext (congrArg (@Fin.val n) h)⟩
  let a : Fin g ↪ Fin n := ⟨fun i => ⟨N+i.val, by omega⟩, by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val n) h))⟩
  let G := univ.map a
  let T := univ \ (univ.map e ∪ G)
  have gc : G.card = g := by simp [G]
  have fresh : Disjoint (univ.map e) G := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    obtain ⟨j, _, he⟩ := mem_map.mp hy
    have he' : N+j.val = i.val := congrArg (@Fin.val n) he
    omega
  have avail : D+r ≤ T.card := by
    rw [show T = univ \ (univ.map e ∪ G) from rfl, card_sdiff_of_subset (subset_univ _),
      card_union_of_disjoint fresh, gc, card_map, card_univ, Fintype.card_fin, card_univ,
      Fintype.card_fin]
    omega
  let M := n*2^(w+1)
  have hb : 0 < N*2^w := by positivity
  have hm : N*2^w ≤ M := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  let row (j : Fin M) := drawClause (base (cycleAt hb j))
  let guard (j : Fin M) := a (cycleAt hg j)
  have hguard (j) : guard j ∈ G := mem_map.mpr ⟨_, mem_univ _, rfl⟩
  let guarded (j) := appendGuard (guard j) (embedClause e (row j))
  have width (j) : (guarded j).vars.card = w+1 := by
    have hn' : guard j ∉ (embedClause e (row j)).vars :=
      fun h => disjoint_left.mp fresh (embedClause_support e (row j) h) (hguard j)
    unfold guarded; rw [appendGuard_width hn', embedClause_width]
    exact congrArg Nat.succ (base (cycleAt hb j)).1.property
  let ω : Sample n (w+1) := fun j => (drawEquiv n (w+1)).symm ⟨guarded j, width j⟩
  have key : (formula ω : Set (Clause (Fin n))) = Set.range guarded := by
    ext c
    rw [mem_coe, mem_formula]
    rfl
  have recover : Set.range row = (formula base : Set (Clause (Fin N))) := by
    ext c
    rw [Set.mem_range, mem_coe, mem_formula]
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨cycleAt hb j,rfl⟩
    · rintro ⟨i,rfl⟩
      let j : Fin M := ⟨i.val,i.isLt.trans_le hm⟩
      have hj : cycleAt hb j = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      exact ⟨j, by unfold row; rw [hj]⟩
  refine ⟨ω, ?_, ?_, ?_⟩
  · rw [key]
    exact ⟨G, by
      rintro _ ⟨j,rfl⟩
      exact appendGuard_sat (hguard j) (fresh.mono_left (embedClause_support e _))⟩
  · intro i
    have mb : M ≤ 8*(N*2^w) := by
      unfold M
      rw [pow_succ]
      linarith only [Nat.mul_le_mul_right (2^w) hn]
    have mg : M ≤ g*2^(w+1)*g :=
      (Nat.mul_le_mul_right (2^(w+1)) hsq).trans_eq (by ring)
    have xg : (univ.filter fun b => i = a b).card ≤ 1 := by
      refine card_le_one_iff.mpr fun {b c} hb hc =>
        a.injective ((mem_filter.mp hb).2.symm.trans (mem_filter.mp hc).2)
    have xb : (univ.filter fun j => i ∈ (base j).1.val.map e).card ≤ 128*w*2^w := by
      by_cases hi : i ∈ univ.map e
      · obtain ⟨x, _, rfl⟩ := mem_map.mp hi
        simpa only [mem_map'] using ob x
      · have he (j) : i ∉ (base j).1.val.map e :=
          fun h => hi (map_subset_map.mpr (subset_univ _) h)
        simp [he]
    change (univ.filter fun j : Fin M =>
      i ∈ insert (a (cycleAt hg j)) ((base (cycleAt hb j)).1.val.map e)).card ≤ _
    simp only [mem_insert,filter_or]
    have ag := (cycle_count hg mg (fun b => i = a b)).trans (Nat.mul_le_mul_left _ xg)
    have ab := (cycle_count hb mb (fun b => i ∈ (base b).1.val.map e)).trans
      (Nat.mul_le_mul_left _ xb)
    exact (card_union_le _ _).trans ((Nat.add_le_add ag ab).trans_eq (by ring))
  · intro K inst
    rw [key]
    exact (embedded_guarded_failure e row guard fresh hguard (by rw [recover]; exact hu)
      (by rw [recover,gc]; exact hard K) (by rw [gc]; exact size)
      (T := T) sdiff_disjoint avail).2

end ProofComplexity
