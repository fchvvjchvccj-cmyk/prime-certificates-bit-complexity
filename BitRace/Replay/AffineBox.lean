import BitRace.SignedRace

/-! 只用一次单位检查和一组一次整式的乘积，无须分解前驱或计算大幂。全表枚举仍不合时限。 -/
namespace BitRace.AffineBox

open Finset

/-- 差值的自然数代表。先约化减数，确保模合数也不会发生截断。 -/
def minus (n x R j i : ℕ) := x*j + n - R*i%n

def product (n x R H : ℕ) :=
  ∏ j ∈ Icc 1 H, ∏ i ∈ Icc 0 H, (x*j+R*i) * minus n x R j i

def Pass (n x R H : ℕ) : Prop := n.Coprime R ∧ n.Coprime (product n x R H)

def test (n x R H : ℕ) : Bool :=
  decide (1 < n ∧ n < H^4 ∧ n.Coprime R ∧ n.Coprime (product n x R H))

/-- 可以分块，在块间或最后检查单位。 -/
def Separate (q x R H : ℕ) :=
  ∀ j, 0 < j → j ≤ H → ∀ i, i ≤ H →
    (x : ZMod q)*j ≠ (R : ZMod q)*i ∧ (x : ZMod q)*j ≠ -((R : ZMod q)*i)

variable {n x R H q j i : ℕ}

theorem minus_iff (hn : 0 < n) (dv : q ∣ n) :
    q ∣ minus n x R j i ↔ (x : ZMod q)*j = (R : ZMod q)*i := by
  have le : R*i%n ≤ x*j+n := by have := Nat.mod_lt (R*i) hn;omega
  have m : ((R*i%n : ℕ) : ZMod q) = ((R*i : ℕ) : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq _ _).of_dvd dv)
  have z : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  rw [← ZMod.natCast_eq_zero_iff,minus,Nat.cast_sub le,Nat.cast_add,z,add_zero,m,
    Nat.cast_mul,Nat.cast_mul,sub_eq_zero]

theorem plus_iff : q ∣ x*j + R*i ↔ (x : ZMod q)*j = -((R : ZMod q)*i) := by
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,eq_neg_iff_add_eq_zero]

theorem clean_iff (hn : 0 < n) (prime : q.Prime) (dv : q ∣ n) :
    q.Coprime (product n x R H) ↔ Separate q x R H := by
  unfold product Separate
  simp only [Nat.coprime_prod_right_iff,Nat.coprime_mul_iff_right,mem_Icc]
  simp only [prime.coprime_iff_not_dvd,minus_iff hn dv,plus_iff]
  constructor
  · intro h j pos hi i le
    exact (h _ ⟨pos,hi⟩ _ ⟨Nat.zero_le _,le⟩).symm
  · rintro h j ⟨pos,hi⟩ i ⟨_,le⟩
    exact (h j pos hi i le).symm

theorem separates (hn : 0 < n) (ok : Pass n x R H) (prime : q.Prime) (dv : q ∣ n) :
    Separate q x R H := (clean_iff hn prime dv).mp (ok.2.of_dvd_left dv)

theorem grid_bound (prime : q.Prime) (unit : q.Coprime R) (sep : Separate q x R H) :
    (H+1)^2 ≤ q := by
  have : Fact q.Prime := ⟨prime⟩
  have gt : H < q := by
    by_contra! h
    apply (sep q prime.pos h 0 (Nat.zero_le _)).1
    simp
  have nz : (R : ZMod q) ≠ 0 := fun h =>
    prime.coprime_iff_not_dvd.mp unit ((ZMod.natCast_eq_zero_iff _ _).mp h)
  let f (z : Fin (H+1) × Fin (H+1)) : ZMod q :=
    (x : ZMod q)*z.1.val + (R : ZMod q)*z.2.val
  have no (a b c d : ℕ) (ha : a ≤ H) (hc : c ≤ H) (hd : d ≤ H) (lt : b < a)
      (eq : (x : ZMod q)*a + (R : ZMod q)*c = (x : ZMod q)*b + (R : ZMod q)*d) :
      False := by
    have main : (x : ZMod q)*((a-b : ℕ) : ZMod q) = (R : ZMod q)*(d:ZMod q) - R*c := by
      rw [Nat.cast_sub lt.le,mul_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (eq.trans (add_comm _ _))
    rcases le_total c d with le|le
    · apply (sep (a-b) (by omega) (by omega) (d-c) (by omega)).1
      rw [Nat.cast_sub le,mul_sub,main]
    · apply (sep (a-b) (by omega) (by omega) (c-d) (by omega)).2
      rw [Nat.cast_sub le,mul_sub,main,neg_sub]
  have inj : Function.Injective f := by
    rintro ⟨a,c⟩ ⟨b,d⟩ eq
    have ai := a.isLt
    have bi := b.isLt
    have ci := c.isLt
    have di := d.isLt
    change (x : ZMod q)*a.val + (R : ZMod q)*c.val =
      (x : ZMod q)*b.val + (R : ZMod q)*d.val at eq
    have ab : a.val = b.val := le_antisymm
      (le_of_not_gt fun lt => no _ _ _ _ (by omega) (by omega) (by omega) lt eq)
      (le_of_not_gt fun lt => no _ _ _ _ (by omega) (by omega) (by omega) lt eq.symm)
    rw [ab] at eq
    have cd := mul_left_cancel₀ nz (add_left_cancel eq)
    exact Prod.ext (Fin.ext ab) (Fin.ext (((ZMod.natCast_eq_natCast_iff _ _ _).mp cd).eq_of_lt_of_lt
      (by omega) (by omega)))
  have count := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_prod,Fintype.card_fin,ZMod.card,sq] using count

theorem sound (hn : 1 < n) (fit : n < H^4) (ok : Pass n x R H) : n.Prime := by
  by_contra bad
  have prime := Nat.minFac_prime (show n ≠ 1 by omega)
  have sq := Nat.minFac_sq_le_self (show 0 < n by omega) bad
  have dv := Nat.minFac_dvd n
  have lower := grid_bound prime (ok.1.of_dvd_left dv)
    (separates (by omega) ok prime dv)
  have up := Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_succ H) 2) 2
  rw [← pow_mul] at up
  exact fit.not_ge (up.trans ((Nat.pow_le_pow_left lower 2).trans sq))

theorem checked (h : test n x R H = true) : n.Prime := by
  obtain ⟨lo,hi,u,c⟩ := of_decide_eq_true h
  exact sound lo hi (x := x) (R := R) ⟨u,c⟩

end BitRace.AffineBox
