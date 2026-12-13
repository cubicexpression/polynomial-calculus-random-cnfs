module
public import ProofComplexity.FarEvent
public import ProofComplexity.Cut

/-! Marking and thinning distant main draws. The ordering used to read the
    windows can be any one realization of the charged description. -/
@[expose] public section
namespace ProofComplexity.Records.Entry
open Finset Real Cut
open scoped Classical

variable {n k h t L H P l G b : ℕ} {x W : ℝ} {u : Entry n k}
    {idx : ℕ → Index n k} {pos : ℕ → Fin n} {a : Index n k → ℕ}
    {F : Finset (Clause (Fin n))} {ω w : Sample n k}

abbrev Tag (n k : ℕ) := Cut.Mark (Index n k)

def level (u : Entry n k) (H G : ℕ) (m : Tag n k) := band G (u.endpoint m.2 - m.1*H)
def dist (u : Entry n k) (H G : ℕ) (m : Tag n k) := 2^(u.level H G m)*G

def restartSet (u : Entry n k) (H : ℕ) (Y : ℕ → Finset (Fin n)) (b : ℕ) :=
  u.T ∪ varsAt u.T u.V (b*H) ∪ Y b

structure Far (u : Entry n k) (t H P l G : ℕ) (R : Finset (Tag n k)) : Prop where
  cut : ∀ m ∈ R, m.1 ∈ cuts t H P
  main : ∀ m ∈ R, m.2 ∈ rowsAt u.T.card u.V t ∧ 2*u.e m.2 ≤ k
  window : ∀ m ∈ R, m.1*H + u.dist H G m ≤ u.endpoint m.2 ∧
    u.endpoint m.2 < m.1*H + 2*u.dist H G m
  count : ∀ b, (R.filter fun m => m.1 = b).card ≤ l
  residue : ∃ f : ℕ → ℕ, ∀ m ∈ R,
    m.1 % period (u.dist H G m) H = f (u.dist H G m)

theorem far_marks (hH : 0 < H) (hg : H ≤ G) (hw : ω ∈ u.farBad t h H P l G W x) :
    ∃ (q : ℕ) (R : Finset (Tag n k)) (Y : ℕ → Finset (Fin n)),
    W ≤ (q:ℝ)*l*x^4 ∧ q*l*H ≤ 20 * ∑ m ∈ R, u.dist H G m ∧
    u.Far t H P l G R ∧ (∀ b ∈ cuts t H P, (Y b).card ≤ 5*l) ∧
    ∀ m ∈ R, (((ω m.2).1.val \ u.restartSet H Y m.1).card:ℝ) ≤
      200*log ((u.dist H G m:ℝ)/h) := by
  obtain ⟨_,J,hj,hm,hb⟩ := mem_filter.mp hw
  choose! Y hy S hs hq hs' using hb
  let M := J.biUnion fun b => (S b).image (Prod.mk b)
  have mem (m : Tag n k) : m ∈ M ↔ m.1 ∈ J ∧ m.2 ∈ S m.1 := by
    obtain ⟨b,j⟩ := m
    simp [M]
  have card : J.card*l ≤ 5*M.card := by
    unfold M
    rw [show J.card*l = ∑ _b ∈ J, l by simp, card_biUnion, mul_sum]
    · apply sum_le_sum
      intro b hb
      rw [card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)]
      exact hq _ hb
    · intro b _ c _ hne
      apply disjoint_left.mpr
      intro j h1 h2
      obtain ⟨_,_,rfl⟩ := mem_image.mp h1
      obtain ⟨_,_,e⟩ := mem_image.mp h2
      exact hne (congrArg Prod.fst e.symm)
  have bounds (m) (hm : m ∈ M) :
      m.1*H + u.dist H G m ≤ u.endpoint m.2 ∧ u.endpoint m.2 < m.1*H + 2*u.dist H G m := by
    obtain ⟨hm1,hm2⟩ := (mem m).mp hm
    have := (hs' _ hm1 _ hm2).2.2.1
    have hw := band_bounds (hH.trans_le hg)
      (show G ≤ u.endpoint m.2 - m.1*H by omega)
    unfold dist level
    omega
  have lo (m : Tag n k) (_ : m ∈ M) : H ≤ u.dist H G m :=
    hg.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨f,hf⟩ := thin M (u.dist H G) hH lo
  let R := M.filter fun m => m.1 % period (u.dist H G m) H = f (u.dist H G m)
  have hr : R ⊆ M := filter_subset _ _
  let Z := fun b => if b ∈ J then Y b else ∅
  refine ⟨J.card,R,Z,hm, ?_, ⟨fun m h => hj ((mem m).mp (hr h)).1, ?_,
    fun m h => bounds m (hr h), ?_, f, fun _ h => (mem_filter.mp h).2⟩, ?_, ?_⟩
  · change M.card*H ≤ 4*∑ m ∈ R, u.dist H G m at hf
    linarith [Nat.mul_le_mul_right H card]
  · intro m h
    obtain ⟨h1,h2⟩ := (mem m).mp (hr h)
    exact ⟨(hs' _ h1 _ h2).1,(hs' _ h1 _ h2).2.1⟩
  · intro b
    by_cases h : b ∈ J
    · have hsub : R.filter (fun m => m.1 = b) ⊆ (S b).image (Prod.mk b) := by
        intro m hm
        obtain ⟨hrm,rfl⟩ := mem_filter.mp hm
        exact mem_image.mpr ⟨_,((mem m).mp (hr hrm)).2,rfl⟩
      exact (card_le_card hsub).trans (card_image_le.trans (hs b h))
    · have he : R.filter (fun m => m.1 = b) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro m hm
        obtain ⟨hrm,rfl⟩ := mem_filter.mp hm
        exact h ((mem m).mp (hr hrm)).1
      simp [he]
  · intro b _
    unfold Z
    split
    next h => exact hy _ h
    next => simp
  · intro m h
    obtain ⟨h1,h2⟩ := (mem m).mp (hr h)
    rw [restartSet, show Z m.1 = Y m.1 from ite_eq_left h1]
    exact (hs' _ h1 _ h2).2.2.2

variable {R : Finset (Tag n k)} {Y : ℕ → Finset (Fin n)}

def windows (u : Entry n k) (pos : ℕ → Fin n) (h H G : ℕ) (m : Tag n k) :=
  (trimmed (u.endpoint m.2) (u.dist H G m) h).image pos

theorem Far.geometry (z : u.Far t H P l G R)
    (r : Description w F u.T L t h idx pos a u.e u.V)
    (hn : u.T.card+t<n) (hh : 0<h) (hH : 0<H) (align : h ∣ H) (hg : H ≤ G)
    (hG : 12*h+30*l ≤ G) (hy : ∀ b ∈ cuts t H P, (Y b).card ≤ 5*l) :
    let T := fun m => u.windows pos h H G m \ u.restartSet H Y m.1
    Cut.Valid R u.V (u.restartSet H Y) T ∧ ∀ m ∈ R, u.dist H G m ≤ 3*(T m).card := by
  obtain ⟨f,hf⟩ := z.residue
  refine distant (l := l) (a := u.endpoint) (d := u.level H G) (G := G) hH hh
    (u.dist H G) (fun _ _ => rfl) ?_ z.window ?_ r.ordered.injective ?_ f hf
  · intro m _
    have hle : G ≤ u.dist H G m := Nat.le_mul_of_pos_left _ (by positivity)
    exact ⟨hg.trans hle,hG.trans hle⟩
  · intro m hm
    have h := (z.main m hm).1
    rw [r.recover_rows hh hn le_rfl (.inl rfl)] at h
    rw [endpoint, r.recover_endpoint hh h]
    exact ⟨(r.endpoint_bounds hh h).1,(r.endpoint_bounds hh h).2.1⟩
  · intro m hm
    have hb := z.cut m hm
    have ht := (Nat.le_add_right _ _).trans (cut_end hH hb)
    rw [restartSet,r.recover_vars hh hn ht (.inr (align.trans (Nat.dvd_mul_left H m.1)))]
    refine (card_le_card ?_).trans (hy m.1 hb)
    intro x hx
    obtain ⟨hx,hmem⟩ := mem_inter.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hi' := Ioc_subset_Ioc_left (Nat.zero_le _) hi
    refine (mem_union.mp hmem).resolve_left (notMem_union.mpr
      ⟨disjoint_right.mp r.ordered.avoid (mem_image_of_mem pos hi'), ?_⟩)
    intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    have := r.ordered.injective (Ioc_subset_Ioc_right ht hj) hi' he
    have := mem_Ioc.mp hj
    have := mem_Ioc.mp hi
    omega

end ProofComplexity.Records.Entry
