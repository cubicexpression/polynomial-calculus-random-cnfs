module
public import ProofComplexity.LocalHall

@[expose] public section
namespace ProofComplexity
open Finset
open scoped Classical
variable {n k d s : ℕ}

def Twin (d s : ℕ) (ω : Sample n k) : Prop :=
  ∃ Z : Finset (Fin n), Z.card = d+2*s ∧
    ∃ X ∈ Z.powersetCard s, ∃ Y ∈ Z.powersetCard s,
      s ≤ ((formula ω).filter fun c => c.vars ⊆ Z \ X ∨ c.vars ⊆ Z \ Y).card

theorem twin_transfer (K : Type*) [Field K] {ω : Sample n k}
    (hs : 1 < s) (hd : k ≤ d) (hu : d+2*s ≤ n)
    (hh : ¬ HallBad (formula ω) s) (ht : ¬ Twin d s ω) :
    ¬ PC (inputs K (formula ω : Set (Clause (Fin n)))) d 1 := by
  apply partition_no_refutation K hs (fun c hc => (formula_width hc).le.trans hd)
  · intro B hb h
    exact sat_of_hall fun A ha => le_of_not_gt fun he =>
      hh ⟨A, ha.trans hb, (card_le_card ha).trans h.le, he⟩
  intro B hb hlow hhigh hN A C _ he ha hc
  obtain ⟨Z,hZ,_,hz⟩ := exists_subsuperset_card_eq (subset_univ (B.biUnion Clause.vars))
    (show (B.biUnion Clause.vars).card ≤ d+2*s by omega) (by simpa using hu)
  have ex (P : Finset (Clause (Fin n))) (hp : P ⊆ B) (h : (P.biUnion Clause.vars).card ≤ d+s) :
      ∃ X ∈ Z.powersetCard s, ∀ c ∈ P, c.vars ⊆ Z \ X := by
    have hsub := (biUnion_subset_biUnion_of_subset_left Clause.vars hp).trans hZ
    have hle : s ≤ (Z \ P.biUnion Clause.vars).card := by
      rw [card_sdiff_of_subset hsub]
      omega
    obtain ⟨X,hx,hsize⟩ := exists_subset_card_eq hle
    refine ⟨X,mem_powersetCard.mpr ⟨hx.trans sdiff_subset,hsize⟩,?_⟩
    intro c hpc i hi
    have hi' := mem_biUnion.mpr ⟨c,hpc,hi⟩
    exact mem_sdiff.mpr ⟨hsub hi',fun hix => (mem_sdiff.mp (hx hix)).2 hi'⟩
  obtain ⟨X,hx,hX⟩ := ex A (by rw [he]; exact subset_union_left) ha
  obtain ⟨Y,hy,hY⟩ := ex C (by rw [he]; exact subset_union_right) hc
  apply ht
  refine ⟨Z,hz,X,hx,Y,hy,hlow.trans (card_le_card ?_)⟩
  intro c h
  refine mem_filter.mpr ⟨hb h,?_⟩
  rw [he] at h
  exact (mem_union.mp h).imp (hX c) (hY c)

private theorem single_count {P : Finset (Fin n)} (hp : P.card = d+s) :
    Fintype.card {x : Draw n k // x.1.val ⊆ P} ≤ (d+s).choose k * 2^k := by
  refine count_cover (P.powersetCard k) (fun T x => x.1.val = T) (by rw [card_powersetCard,hp]) ?_ ?_
  · exact fun x h => ⟨x.1.val,mem_powersetCard.mpr ⟨h,x.1.property⟩,rfl⟩
  · exact fun T h => signs_le k T (mem_powersetCard.mp h).2.le

theorem twin_count (n k d s : ℕ) (hu : d+2*s ≤ n) :
    Fintype.card {ω : Sample n k // Twin d s ω} ≤
      2^n * (n.choose s ^ 2 * ((n*2^k).choose s *
        ((2 * ((d+s).choose k * 2^k))^s * (n.choose k * 2^k)^(n*2^k-s)))) := by
  let D (P Q : Finset (Fin n)) (c : Clause (Fin n)) := c.vars ⊆ P ∨ c.vars ⊆ Q
  refine count_cover ((univ : Finset (Fin n)).powersetCard (d+2*s))
    (fun Z ω => ∃ X ∈ Z.powersetCard s, ∃ Y ∈ Z.powersetCard s,
      s ≤ ((formula ω).filter (D (Z \ X) (Z \ Y))).card) ?_ ?_ ?_
  · have sub : (univ : Finset (Fin n)).powersetCard (d+2*s) ⊆ univ.powerset :=
      fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
    exact (card_le_card sub).trans (by simp)
  · rintro ω ⟨Z,hz,h⟩
    exact ⟨Z,mem_powersetCard.mpr ⟨subset_univ _,hz⟩,h⟩
  intro Z hz
  have hZ := (mem_powersetCard.mp hz).2
  have hbound : (Z.powersetCard s).card ≤ n.choose s := by
    rw [card_powersetCard,hZ]
    exact Nat.choose_le_choose _ hu
  rw [sq, Nat.mul_assoc]
  refine count_cover (Z.powersetCard s) (fun X ω => ∃ Y ∈ Z.powersetCard s,
    s ≤ ((formula ω).filter (D (Z \ X) (Z \ Y))).card) hbound (fun _ h => h) ?_
  intro X hx
  refine count_cover (Z.powersetCard s) (fun Y ω =>
    s ≤ ((formula ω).filter (D (Z \ X) (Z \ Y))).card) hbound (fun _ h => h) ?_
  intro Y hy
  apply count_many
  refine count_cover ({Z \ X, Z \ Y} : Finset _) (fun P x => x.1.val ⊆ P)
    (by simpa using card_insert_le (Z \ X) {Z \ Y}) ?_ ?_
  · rintro x (h | h)
    · exact ⟨_,mem_insert_self _ _,h⟩
    · exact ⟨_,mem_insert_of_mem (mem_singleton_self _),h⟩
  intro P hp
  apply single_count
  obtain ⟨hx,hxs⟩ := mem_powersetCard.mp hx
  obtain ⟨hy,hys⟩ := mem_powersetCard.mp hy
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl|rfl <;> simp only [card_sdiff_of_subset hx,card_sdiff_of_subset hy] <;> omega

theorem twin_prob (hk : k ≤ n) (hu : d+2*s ≤ n) :
    prob (n := n) (k := k) (Twin d s) ≤
      2^n * ((n.choose s : ℝ)^2 * (((n*2^k).choose s : ℝ) *
        (2 * (((d+s : ℕ) : ℝ)/n)^k)^s)) := by
  have hpos : 0 < n.choose k * 2^k := Nat.mul_pos (Nat.choose_pos hk) (by positivity)
  have hs : s ≤ n*2^k := (show s ≤ n by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have he : 2 * ((↑((d+s).choose k) : ℝ) * 2^k) ≤
      (2 * (((d+s : ℕ) : ℝ)/n)^k) * ((n.choose k : ℝ) * 2^k) := by
    rw [mul_assoc, ← mul_assoc ((((d+s : ℕ) : ℝ)/n)^k), mul_comm _ (n.choose k : ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (choose_frac_le k (show d+s ≤ n by omega)) (by positivity)) (by positivity)
  unfold prob
  rw [card_sample]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (Nat.cast_le.mpr (twin_count n k d s hu)).trans ?_
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_assoc, mul_assoc (_ ^ 2 : ℝ), mul_assoc ((n*2^k).choose s : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he s)
    (by positivity)).trans_eq ?_
  rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hs]

end ProofComplexity
