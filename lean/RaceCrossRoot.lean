import RaceCrossCriterion

/-! 模四余三时，底数 2 的雅可比符号只由模八余数决定。
    归一化六分之一幂的非平凡三次单位根给出前驱证据。 -/
namespace BitRace.PlusTrace.Cross

variable {n d r w : ℕ}

def root (n : ℕ) : ZMod n :=
  let z := (2:ZMod n)^((n-1)/6)
  if n%8=3 then -z else z

def Strong (n : ℕ) := (root n)^2 + root n + 1 = 0

theorem root_prime (hp : n.Prime) (h4 : n%4=3) (h3 : n%3=1) :
    root n = 1 ∨ Strong n := by
  have : Fact n.Prime := ⟨hp⟩
  have ho := Nat.odd_iff.mpr (show n%2=1 by omega)
  have he := Prefix.euler hp 2
  rw [Nat.cast_ofNat,jacobiSym.at_two ho,← ZMod.natCast_mod n 8,
    show n/2=(n-1)/6*3 by omega,pow_mul,Nat.cast_ofNat] at he
  have hc : (root n)^3 = 1 := by
    rw [root]
    split
    next h =>
      rw [h] at he
      have ht : ((2:ZMod n)^((n-1)/6))^3 = -1 := by simpa using he.symm
      rw [neg_pow,ht];norm_num
    next h =>
      rw [show n%8=7 by omega] at he
      simpa using he.symm
  have ht : (root n-1)*((root n)^2+root n+1) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp ht with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr h

theorem force (h4 : n%4=3) (h3 : n%3=1) (hn : n-1=3^(r+1)*w) (hs : Strong n) :
    LeftRule n (3^(r+1)) := by
  intro d hd hv
  have : Fact d.Prime := ⟨hd⟩
  have h₂ : 2 < d := by
    have := hd.two_le
    by_contra! h
    rw [show d=2 by omega] at hv
    omega
  have h₃ : (3:ZMod d) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod d) (n := 3),Ne,ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    rw [show d=3 by omega] at hv
    omega
  let f := ZMod.castHom hv (ZMod d)
  let z := f (root n)
  have ht : z^2+z+1=0 := by
    have hh := congrArg f hs
    rw [map_add,map_add,map_pow,map_one,map_zero] at hh
    exact hh
  have hc : (z^2)^3=1 := by
    have he : z^3=1 := by linear_combination (z-1)*ht
    rw [← pow_mul,mul_comm,pow_mul,he,one_pow]
  have hne : z^2 ≠ 1 := by
    intro h
    have hz : z = -2 := by linear_combination ht-h
    rw [hz] at h
    exact h₃ (by linear_combination h)
  have he : (n-1)/6*2=3^r*w := by
    rw [pow_succ',mul_assoc] at hn
    omega
  have hz : z^2=(2:ZMod d)^(3^r*w) := by
    rw [← he,pow_mul]
    unfold z root
    split <;> simp [map_ofNat]
  rw [hz] at hc hne
  have h₀ : (2:ZMod d) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod d) (n := 2),Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) h₂
  exact Lift.ternary hc hne (ZMod.pow_card_sub_one_eq_one h₀)

end BitRace.PlusTrace.Cross
