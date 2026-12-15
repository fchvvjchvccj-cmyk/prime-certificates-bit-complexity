import BitRace.Replay.AffineBox

/-! 素数上失败对应的整数积至多落入 2(H+1) 个余类。计数无须求逆、分解或模幂。 -/
namespace BitRace.AffineBox

open Finset WordScan
variable {p n R H : ℕ}

def quarter (b : ℕ) := (b+3)/4
def side (b : ℕ) := 2^quarter b
def span (b : ℕ) := width b+4+quarter b
def sizeTest (n x R : ℕ) := test n x R (side n.size)

theorem fits (n : ℕ) : n < (side n.size)^4 := by
  rw [side,← pow_mul]
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by unfold quarter;omega))

theorem small_product {z : Bits} {j : ℕ} (len : z.length = width p.size)
    (pos : 0 < j) (lim : j ≤ side p.size) :
    0 < Marked.base z*j ∧ Marked.base z*j < 2^span p.size := by
  obtain ⟨lo,hi⟩ := Marked.interval z
  rw [len] at hi
  have px : 0 < Marked.base z := lt_of_lt_of_le (by positivity) lo
  refine ⟨Nat.mul_pos px pos,?_⟩
  rw [span,pow_add]
  exact (Nat.mul_lt_mul_of_pos_right hi pos).trans_le (Nat.mul_le_mul_left _ lim)

theorem bound_size {n : ℕ} (hb : 2048 ≤ n.size) : 2^span n.size ≤ n := by
  apply le_trans _ (Nat.lt_size.mp (by omega : n.size-1 < n.size))
  exact Nat.pow_le_pow_right (by decide) (by unfold span width quarter;omega)

def targets (p R H : ℕ) : Finset (ZMod p) :=
  ((Icc 0 H).image fun i : ℕ => (R : ZMod p)*i) ∪
  ((Icc 0 H).image fun i : ℕ => -((R : ZMod p)*i))

theorem target_count (p R H : ℕ) : (targets p R H).card ≤ 2*(H+1) := by
  unfold targets
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
    (by simp [Nat.card_Icc];omega))

theorem collision {x : ℕ}
    (bad : ¬ Separate p x R (side p.size)) :
    ∃ j, 0 < j ∧ j ≤ side p.size ∧ ((x*j : ℕ) : ZMod p) ∈ targets p R (side p.size) := by
  unfold Separate at bad
  push Not at bad
  obtain ⟨j,pos,le,i,hi,ne⟩ := bad
  refine ⟨j,pos,le,?_⟩
  rw [Nat.cast_mul]
  have mem : i ∈ Icc 0 (side p.size) := mem_Icc.mpr ⟨Nat.zero_le _,hi⟩
  by_cases eq : (x : ZMod p)*j = (R : ZMod p)*i
  · exact mem_union_left _ (mem_image.mpr ⟨i,mem,eq.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨i,mem,(ne eq).symm⟩)

theorem witness (hp : p.Prime) (cop : p.Coprime R) {x : ℕ}
    (fail : sizeTest p x R = false) :
    ∃ j, 0 < j ∧ j ≤ side p.size ∧ ((x*j : ℕ) : ZMod p) ∈ targets p R (side p.size) := by
  have bad : ¬ Separate p x R (side p.size) := by
    intro good
    have unit := (clean_iff hp.pos hp (dvd_refl p)).mpr good
    have pass : sizeTest p x R = true := decide_eq_true ⟨hp.one_lt,fits _,cop,unit⟩
    exact Bool.false_ne_true (fail.symm.trans pass)
  exact collision bad

theorem max_divisors (b : ℕ) :
    ShortOrder.maxDiv (2^span b) ^ 8 ≤ 2^(153+span b) := by
  obtain ⟨m,h,eq⟩ := exists_mem_eq_sup (range (2^span b))
    (nonempty_range_iff.mpr (by positivity)) (fun i => i.divisors.card)
  rw [ShortOrder.maxDiv,eq,pow_add]
  exact (ShortOrder.tau_eighth _).trans (Nat.mul_le_mul_left _ (mem_range.mp h).le)

theorem collision_count (hb : 2048 ≤ p.size)
    {D : Finset Bits} (len : ∀ z ∈ D, z.length = width p.size)
    (bad : ∀ z ∈ D, ¬ Separate p (Marked.base z) R (side p.size)) :
    D.card ≤ ShortOrder.maxDiv (2^span p.size) * (2*(side p.size+1)) := by
  classical
  have supplies (z) (h : z ∈ D) := collision (bad z h)
  choose! j hj using supplies
  let m (z : Bits) := Marked.base z * j z
  let f (z : Bits) := (m z : ZMod p)
  have small (z) (h : z ∈ D) : 0 < m z ∧ m z < 2^span p.size :=
    small_product (len z h) (hj z h).1 (hj z h).2.1
  refine le_trans ?_ (Nat.mul_le_mul_left _ (target_count p R (side p.size)))
  apply card_le_mul_card_image_of_maps_to (f := f) (fun z h => (hj z h).2.2)
  intro v _
  by_cases mem : (D.filter fun z => f z = v).Nonempty
  · obtain ⟨z,hz⟩ := mem
    obtain ⟨hz,eq⟩ := mem_filter.mp hz
    have sm := small z hz
    have bound : (m z).divisors.card ≤ ShortOrder.maxDiv (2^span p.size) :=
      Finset.le_sup (f := fun i => i.divisors.card) (mem_range.mpr sm.2)
    refine le_trans ?_ bound
    apply card_le_card_of_injOn Marked.base
    · intro y hy
      obtain ⟨hy,ey⟩ := mem_filter.mp hy
      have same : m y = m z :=
        ((ZMod.natCast_eq_natCast_iff _ _ _).mp (ey.trans eq.symm)).eq_of_lt_of_lt
          ((small y hy).2.trans_le (bound_size hb)) (sm.2.trans_le (bound_size hb))
      exact Nat.mem_divisors.mpr ⟨⟨j y,same.symm⟩,sm.1.ne'⟩
    · exact Marked.injective.injOn
  · rw [not_nonempty_iff_eq_empty.mp mem]
    exact Nat.zero_le _

theorem miss_count (hp : p.Prime) (hb : 2048 ≤ p.size) (cop : p.Coprime R)
    {D : Finset Bits} (len : ∀ z ∈ D, z.length = width p.size)
    (bad : ∀ z ∈ D, sizeTest p (Marked.base z) R = false) :
    D.card ≤ ShortOrder.maxDiv (2^span p.size) * (2*(side p.size+1)) := by
  refine collision_count (R := R) hb len ?_
  intro z hz sep
  have unit := (clean_iff hp.pos hp (dvd_refl p)).mpr sep
  have pass : sizeTest p (Marked.base z) R = true := decide_eq_true ⟨hp.one_lt,fits _,cop,unit⟩
  exact Bool.false_ne_true ((bad z hz).symm.trans pass)

end BitRace.AffineBox
