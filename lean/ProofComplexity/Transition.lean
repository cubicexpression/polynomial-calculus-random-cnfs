module
public import ProofComplexity.Retire
public import ProofComplexity.Recovery
public import ProofComplexity.RetirePrice

/-! One step of the predetermined lists of Round 13 §6. -/
@[expose] public section
namespace ProofComplexity.Records
open Finset Real
open scoped Classical

structure Entry (n k : ℕ) where
  T : Finset (Fin n)
  V : Index n k → Finset (Fin n)
  e : Index n k → ℕ
  A : Finset (Index n k)
  pool : Index n k → Finset (Fin n)

variable {n k t h L H l P d : ℕ} {x W y : ℝ} {ω : Sample n k} {B : Finset (Clause (Fin n))}
    {idx : ℕ → Index n k} {pos : ℕ → Fin n} {a : Index n k → ℕ}

def Entry.Valid (u : Entry n k) (L d t h : ℕ) :=
  ((u.V,u.e),u.T) ∈ detailed n k L d t h ∧ u.A ⊆ rowsAt u.T.card u.V t

def Entry.endpoint (u : Entry n k) (j : Index n k) := (u.V j).card - u.T.card

def Entry.grouped (u : Entry n k) (H l : ℕ) :=
  ∃ Q : ℕ → Finset (Fin n), (∀ j ∈ u.A, u.pool j = Q ((u.endpoint j-1)/H+1)) ∧
    ∀ b, (Q b).card ≤ H+4*l

def Entry.available (u : Entry n k) (H b : ℕ) :=
  (u.A.filter fun j => b*H-H < u.endpoint j ∧ u.endpoint j ≤ b*H).biUnion u.pool

abbrev Choice (n k t H P : ℕ) :=
  Finset (Index n k) × (↥(cuts t H P) → Finset (Fin n))

noncomputable def Entry.options (u : Entry n k) (t H P l : ℕ) (W x : ℝ) :
    Finset (Choice n k t H P) :=
  (u.A.powerset.filter fun R => (R.card : ℝ) ≤ 20*W/x^2) ×ˢ
    Fintype.piFinset fun b : ↥(cuts t H P) =>
      (u.available H b.val).powerset.filter fun Y => Y.card ≤ 4*l

def Entry.nextPool (u : Entry n k) (c : Choice n k t H P) (b : ℕ) :=
  if hb : b ∈ cuts t H P then
    (varsAt u.T u.V (b*H) \ varsAt u.T u.V (b*H-H)) ∪ c.2 ⟨b,hb⟩
  else ∅

def Entry.child (u : Entry n k) (c : Choice n k t H P) : Entry n k :=
  { u with A := u.A \ c.1, pool := fun j =>
      if j ∈ u.A \ c.1 then u.nextPool c ((u.endpoint j-1)/H+1) else u.pool j }

variable {u : Entry n k} {c : Choice n k t H P}

theorem Entry.Valid.child (v : u.Valid L d t h) (c : Choice n k t H P) :
    (u.child c).Valid L d t h := ⟨v.1, sdiff_subset.trans v.2⟩

theorem Entry.grouped.available {H₀ l₀ : ℕ} (g : u.grouped H₀ l₀) (h₀ : 0 < H₀)
    (hle : H ≤ H₀) (b : ℕ) : (u.available H b).card ≤ 2*(H₀+4*l₀) := by
  obtain ⟨Q,hp,hq⟩ := g
  exact two_pools h₀ hle Q hp hq (filter_subset _ _) (m := b*H)
    (fun _ hj => (mem_filter.mp hj).2)

theorem Entry.options_card (hx : 10 ≤ x) (hy : 1 ≤ y) (ha : (u.A.card : ℝ) ≤ W)
    (hp : ∀ b ∈ cuts t H P, ((u.available H b).card : ℝ) ≤ y*l) :
    ((u.options t H P l W x).card : ℝ) ≤
      exp (41*W*log x/x^2 + (↑(t/H) : ℝ)*(l*(1+4*log y))) := by
  rw [options, card_product, Fintype.card_piFinset, Nat.cast_mul, Nat.cast_prod, exp_add]
  refine mul_le_mul (retirement_price hx ha (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))
    ?_ (by positivity) (by positivity)
  have hq : (cuts t H P).card ≤ t/H := by
    rw [cuts, Nat.card_Ioc, Nat.sub_zero]
    exact Nat.div_le_div_right (Nat.sub_le _ _)
  refine (prod_le_prod₀ (fun _ _ => by positivity) (fun b _ =>
    cover_price hy (hp b.val b.property) (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))).trans ?_
  rw [prod_const, card_univ, Fintype.card_coe, ← exp_nat_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hq)
    (by have := log_nonneg hy; positivity))

private theorem Entry.recover_block (r : Description ω B u.T L t h idx pos a u.e u.V)
    (hh : 0 < h) (hn : u.T.card+t < n) (hH : 0 < H) (align : h ∣ H)
    {b : ℕ} (hb : b ∈ cuts t H P) :
    varsAt u.T u.V (b*H) \ varsAt u.T u.V (b*H-H) = block pos H b := by
  have ht := (Nat.le_add_right _ _).trans (cut_end hH hb)
  have hd := align.trans (Nat.dvd_mul_left H b)
  rw [r.recover_vars hh hn ht (.inr hd), r.recover_vars hh hn ((Nat.sub_le _ _).trans ht)
    (.inr (Nat.dvd_sub hd align)), block]

theorem Entry.Valid.child_grouped (v : u.Valid L d t h) (hh : 0 < h) (hn : d+t < n)
    (hH : 0 < H) (align : h ∣ H) (hc : c ∈ u.options t H P l W x) :
    (u.child c).grouped H l := by
  obtain ⟨ω,B,idx,pos,a,hd,r⟩ := mem_detailed.mp v.1
  refine ⟨u.nextPool c, fun j hj => ite_eq_left hj, ?_⟩
  intro b
  rw [nextPool]
  split
  next hb =>
    rw [Entry.recover_block r hh (by rw [hd]; exact hn) hH align hb]
    have hY := Fintype.mem_piFinset.mp (mem_product.mp hc).2 ⟨b,hb⟩
    exact (card_union_le _ _).trans (Nat.add_le_add
      (block_card r.ordered.injective ((Nat.le_add_right _ _).trans (cut_end hH hb)))
      (mem_filter.mp hY).2)
  next => simp

/-- Only the new row events are required at the next level. No choice of
    matching or particular realization is imposed on their probability law. -/
theorem Entry.propagate (r : Description ω B u.T L t h idx pos a u.e u.V)
    (hh : 0 < h) (hn : u.T.card+t < n) (hH : 0 < H) (align : h ∣ H)
    (ha : u.A ⊆ rowsAt u.T.card u.V t) (hs : ω ∈ rowSamples u.V u.pool u.e)
    (bound : ∀ q : ℕ, q ≤ (successes ω B u.T idx pos u.A t H P l).card * H +
        (2*P+H) + (t/H)*(4*l) → (q : ℝ) ≤ 20*W/x^2) :
    ∃ c ∈ u.options t H P l W x, ω ∈ rowSamples u.V (u.child c).pool u.e := by
  rw [r.recover_rows hh hn le_rfl (.inl rfl)] at ha
  have old := fun j => ((mem_filter.mp hs).2 j).2
  obtain ⟨R,hR,hq,Y,hY,hj⟩ := r.retire hh hH align ha (fun j _ => old j) P l
  let c : Choice n k t H P := (R,fun b => Y b.val)
  refine ⟨c, mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hR, bound _ hq⟩,
    Fintype.mem_piFinset.mpr ?_⟩, r.sample _ ?_⟩
  · intro b
    obtain ⟨h1,h2⟩ := hY b.val b.property
    refine mem_filter.mpr ⟨mem_powerset.mpr (h2.trans (biUnion_subset.mpr ?_)), h1⟩
    intro j hj'
    obtain ⟨ha',hb⟩ := mem_inter.mp hj'
    refine subset_biUnion_of_mem u.pool (mem_filter.mpr ⟨ha', ?_⟩)
    rw [endpoint, r.recover_endpoint hh (ha ha')]
    exact (r.mem_block_iff hh align ((Nat.le_add_right _ _).trans (cut_end hH b.property))
      (ha ha')).mp hb
  · intro j h
    change (ω j).1.val \ u.V j ⊆ if j ∈ u.A \ R then
      u.nextPool c ((u.endpoint j-1)/H+1) else u.pool j
    split
    next hj' =>
      obtain ⟨hb, _, hsub⟩ := hj j hj'
      rw [endpoint, r.recover_endpoint hh h, nextPool, dite_eq_left hb,
        Entry.recover_block r hh hn hH align hb]
      exact hsub
    next => exact old j

end ProofComplexity.Records
