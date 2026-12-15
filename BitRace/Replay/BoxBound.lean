import BitRace.Replay.BoxRate

/-! 固定单位系数下的素数失败率。可直接使用蒙哥马利基数，无需求逆。 -/
namespace BitRace.AffineBox
open WordScan

theorem log_small (b : ℕ) (hb : 2048 ≤ b) : 64*b.size ≤ b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases h : b < 4096
    · have lim : b.size ≤ 12 := Nat.size_le.mpr h
      omega
    have lo := ih (b/2) (by omega) (by omega)
    have eq := EF.Criterion.Binary.half_size (e := b) (by omega)
    rw [eq,mul_add,mul_one]
    omega

theorem exponent {b : ℕ} (hb : 2048 ≤ b) :
    (b/32 + (quarter b+2))*8 + (153+span b) < width b*8 := by
  unfold span width quarter
  omega

variable {n p H R : ℕ}

theorem count_bound (hb : 2048 ≤ p.size) {D : Finset Bits}
    (count : D.card ≤ ShortOrder.maxDiv (2^span p.size) * (2*(side p.size+1))) :
    2^(p.size/32)*D.card < 2^width p.size := by
  have high : 2*(side p.size+1) ≤ 2^(quarter p.size+2) := by
    rw [side,pow_add]
    have : 0 < (2:ℕ)^quarter p.size := by positivity
    omega
  let M := ShortOrder.maxDiv (2^span p.size)
  have d : D.card ≤ 2^(quarter p.size+2)*M := by
    rw [mul_comm]
    exact count.trans (Nat.mul_le_mul_left _ high)
  have exp := exponent hb
  have cap : (2^(p.size/32)*D.card)^8 < (2^width p.size)^8 := by
    calc
      _ ≤ (2^(p.size/32)*(2^(quarter p.size+2)*M))^8 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ d) _
      _ = 2^((p.size/32+(quarter p.size+2))*8)*M^8 := by
        rw [← mul_assoc,← pow_add,mul_pow,← pow_mul]
      _ ≤ 2^((p.size/32+(quarter p.size+2))*8)*2^(153+span p.size) :=
        Nat.mul_le_mul_left _ (max_divisors p.size)
      _ < _ := by
        rw [← pow_add,← pow_mul]
        exact Nat.pow_lt_pow_right (by decide) exp
  exact lt_of_not_ge fun h => cap.not_ge (Nat.pow_le_pow_left h _)

theorem few (hp : p.Prime) (hb : 2048 ≤ p.size) (cop : p.Coprime R)
    {D : Finset Bits} (len : ∀ z ∈ D, z.length = width p.size)
    (bad : ∀ z ∈ D, sizeTest p (Marked.base z) R = false) :
    2^(p.size/32)*D.card < 2^width p.size :=
  count_bound hb (miss_count hp hb cop len bad)

theorem rare (hp : p.Prime) (hb : 2048 ≤ p.size) (cop : p.Coprime R)
    {D : Finset Bits} (len : ∀ z ∈ D, z.length = width p.size)
    (bad : ∀ z ∈ D, sizeTest p (Marked.base z) R = false) :
    2*p.size*D.card < 2^width p.size := by
  have lg := log_small _ hb
  have lt : 2*p.size ≤ 2^(p.size/32) := by
    refine le_trans (b := 2^(p.size.size+1)) ?_ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_size_self _).le
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ lt) (few hp hb cop len bad)

theorem has_certificate (hp : p.Prime) (hb : 2048 ≤ p.size) (cop : p.Coprime R) :
    ∃ z : Bits, z.length = width p.size ∧ sizeTest p (Marked.base z) R = true := by
  let d := width p.size
  let D := Finset.univ.image (EF.Criterion.LargeOrder.tape d)
  by_contra! fail
  have len (z) (h : z ∈ D) : z.length = width p.size := by
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h
    exact EF.Criterion.LargeOrder.length _
  have count := rare hp hb cop len (fun z h => Bool.eq_false_iff.mpr (fail z (len z h)))
  have eq : D.card = 2^d := by
    rw [show D = Finset.univ.image (EF.Criterion.LargeOrder.tape d) from rfl,
      Finset.card_image_of_injective _ (EF.Criterion.LargeOrder.tape_inj d),Finset.card_univ,
      Fintype.card_fin]
  rw [eq] at count
  exact count.not_ge (Nat.le_mul_of_pos_left _ (by omega))

theorem prime_iff (hb : 2048 ≤ n.size) (cop : n.Coprime R) :
    n.Prime ↔ ∃ z : Bits, z.length = width n.size ∧ sizeTest n (Marked.base z) R = true := by
  exact ⟨fun hp => has_certificate hp hb cop,fun ⟨_,_,h⟩ => checked h⟩

end BitRace.AffineBox
