import RaceCoverTest

/-! 子集只用于证明计数。算法的停止判据只算位移、乘法及比较。 -/
namespace BitRace.PlusTrace.Cover
open Finset Polynomial
variable {n r d : ℕ} {l : List ℕ}

def radius (n : ℕ) := 2^((n.size+2)/3)
def volume (n r : ℕ) (l : List ℕ) :=
  r * radius n * min (radius n) (2^l.length)

theorem room (n : ℕ) : n < radius n ^ 3 := by
  rw [radius,← pow_mul,← Nat.size_le];omega

def subs : List ℕ → Finset ℕ
  | [] => {1}
  | q::s => subs s ∪ (subs s).image (q*·)

theorem size_subs (l : List ℕ) : (subs l).card ≤ 2^l.length := by
  induction l with
  | nil => simp [subs]
  | cons q l ih =>
    rw [subs,List.length_cons,pow_succ]
    apply (card_union_le _ _).trans
    have := card_image_le (f := (q*·)) (s := subs l)
    omega

theorem listed (hp : ∀ q ∈ l, Nat.Prime q) (hd : d ∣ l.prod) : d ∈ subs l := by
  induction l generalizing d with
  | nil => simpa [subs] using hd
  | cons q l ih =>
    have h := hp q (by simp)
    have hl : ∀ t ∈ l, Nat.Prime t := fun t ht => hp t (by simp [ht])
    rw [List.prod_cons] at hd
    rw [subs,mem_union]
    by_cases hq : q ∣ d
    · obtain ⟨k,rfl⟩ := hq
      exact Or.inr (mem_image.mpr ⟨k,ih hl ((Nat.mul_dvd_mul_iff_left h.pos).mp hd),rfl⟩)
    · exact Or.inl (ih hl ((h.coprime_iff_not_dvd.mpr hq).symm.dvd_of_dvd_mul_left hd))

def small (n : ℕ) (l : List ℕ) := range (radius n) ∩ subs l

variable {p : ℕ} [Fact p.Prime]

noncomputable def excluded (p r : ℕ) (l : List ℕ) [Fact p.Prime] :=
  (small p l).biUnion (fun i => nthRootsFinset (r*i) (1:ZMod p))

theorem excluded_bound (r : ℕ) (l : List ℕ) :
    (excluded p r l).card ≤ volume p r l := by
  have h : (small p l).card ≤ min (radius p) (2^l.length) :=
    le_min ((card_le_card inter_subset_left).trans (card_range _).le)
      ((card_le_card inter_subset_right).trans (size_subs _))
  unfold excluded
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ small p l, r*radius p := by
      apply sum_le_sum
      intro i hi
      exact (Duo.root_count _ _).trans (Nat.mul_le_mul_left r (mem_range.mp (mem_inter.mp hi).1).le)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,mul_comm,volume]
      exact Nat.mul_le_mul_left _ h

def winners (p r : ℕ) (l : List ℕ) [Fact p.Prime] :=
  (univ : Finset (ZMod p)).filter fun x => check p r l x.val=true

theorem count (h : Part p r l) : p ≤ (winners p r l).card + volume p r l + 1 := by
  have hp := (Fact.out : p.Prime)
  have hn := hp.one_lt
  have hs : univ ⊆ (winners p r l ∪ excluded p r l) ∪ {0} := by
    intro x _
    by_cases hx : x=0
    · simp [hx]
    apply mem_union_left
    by_cases hw : p < orderOf (x^r)^3
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,success h x hx hw⟩)
    apply mem_union_right
    let d := orderOf (x^r)
    have hd : d ∣ l.prod := by
      apply orderOf_dvd_iff_pow_eq_one.mpr
      rw [← pow_mul,← h.split,ZMod.pow_card_sub_one_eq_one hx]
    have hl : 0<r*l.prod := by rw [← h.split];omega
    have ht : d < radius p :=
      (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp ((le_of_not_gt hw).trans_lt (room p))
    have hu := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_mul_pos_left hl)
    refine mem_biUnion.mpr ⟨d,mem_inter.mpr ⟨mem_range.mpr ht,listed h.prime hd⟩,?_⟩
    apply (mem_nthRootsFinset (Nat.mul_pos (Nat.pos_of_mul_pos_right hl) hu) _).mpr
    rw [pow_mul];exact pow_orderOf_eq_one _
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [card_univ,ZMod.card,card_singleton] at hc
  have := card_union_le (winners p r l) (excluded p r l)
  have := excluded_bound (p:=p) r l
  omega

end BitRace.PlusTrace.Cover
