import RacePrefixSearch

/-! 模 24 的固定分流。7 类取 t=3，15 类直接由小因子 3 拒绝。
    同余类以外保留二分算法。 -/

namespace BitRace.PlusTrace.Prefix

variable {p : ℕ}

theorem three (h : p%24 = 7) : Good p 3 := by
  have ho := Nat.odd_iff.mpr (show p%2=1 by omega)
  have h2 := jacobiSym.at_two ho
  rw [← ZMod.natCast_mod p 8,show p%8=7 by omega] at h2
  have h3 := jacobiSym.quadratic_reciprocity_if (by decide : 3%2=1) (Nat.odd_iff.mp ho)
  rw [ite_eq_left ⟨by decide,by omega⟩,jacobiSym.mod_left (p:ℤ) 3,
    ← Int.natCast_mod,show p%3=1 by omega,Nat.cast_one,jacobiSym.one_left] at h3
  exact ⟨by decide,h3.symm,h2⟩

def pick (n : ℕ) : ℕ × ℕ :=
  if n%24 = 7 then (3,0) else locate n

theorem pick_good (hp : p.Prime) (h4 : p%4=3) : Good p (pick p).1 := by
  rw [pick]
  split
  · exact three (by assumption)
  · exact good hp h4

theorem pick_cost (p : ℕ) : (pick p).2 ≤ p.size.size := by
  rw [pick]
  split
  · exact Nat.zero_le _
  · exact cost p

theorem composite15 (h : p%24 = 15) : ¬ p.Prime := by
  intro hp
  have := (Nat.dvd_prime hp).mp (by omega : 3 ∣ p)
  omega

end BitRace.PlusTrace.Prefix
