import RaceCoupledPivot

/-! 非对称短商不得交换。先对所有除数建立符号，再对同一个 x 合并。 -/
namespace BitRace.Coupled
open OrbitEnd.Joint.SumGate Radix.Band Twist.Six
variable {s k n x F U V : ℕ}

theorem side (two : 2≤n) (odd : n%2=1) (a : 3 ∣ n-1) (h : level s k ∣ n+1)
    (w : ZMod n) (v : gate w 1 (last s k)=0) (div : x ∣ n) :
    x ≡ 1 [MOD 3*level s k] ∨ x ≡ n [MOD 3*level s k] := by
  have cp : Nat.Coprime 3 (level s k) := ((by decide : Nat.Coprime 3 2).pow_right _).mul_right
    ((by decide : Nat.Coprime 3 7).pow_right _)
  have na := ((Nat.modEq_iff_dvd' (show 1≤n by omega)).mpr a).symm
  have sq : n^2 ≡ 1 [MOD 3*level s k] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
    refine ⟨by simpa using na.pow 2,?_⟩
    have z := Nat.modEq_zero_iff_dvd.mpr h
    have e := z.mul_left n
    rw [mul_add,mul_one,mul_zero,←sq] at e
    exact Nat.ModEq.add_right_cancel' n (e.trans (by rw [add_comm 1];exact z.symm))
  apply signs (by omega : 0<n) _ sq x div
  intro p hp d
  have gt : 3<p := by
    have := hp.two_le
    by_contra! l
    interval_cases p <;> omega
  have ne : p≠7 := by
    have := (dvd_mul_of_dvd_right (dvd_pow_self 7 (Nat.succ_ne_zero k)) (2^(s+2))).trans h
    intro e;rw [e] at d;omega
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨f,t⟩ := factors hp gt ne d w 1 v (.inr (by rw [map_one];exact one_ne_zero))
  have p3 := ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr f).symm
  rcases t with t|t
  · left;exact (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
      ⟨p3,((Nat.modEq_iff_dvd' hp.one_lt.le).mpr t).symm⟩
  · right;exact (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
      ⟨p3.trans na.symm,Nat.ModEq.add_right_cancel' 1
        ((Nat.modEq_zero_iff_dvd.mpr t).trans (Nat.modEq_zero_iff_dvd.mpr h).symm)⟩

theorem window (two : 2≤n) (odd : n%2=1) (a : 3 ∣ n-1) (h : level s k ∣ n+1)
    (w : ZMod n) (v : gate w 1 (last s k)=0) (div : x ∣ n)
    (cp : (3*level s k).Coprime F) (orb : x ≡ n [MOD F] ∨ x ≡ n^2 [MOD F])
    (up : 0<U) (vp : 0<V) (unitN : n.Coprime (3*level s k*F))
    (gap : 7^7*V^3*U^10<(3*level s k*F)^21) :
    ∃ i ∈ [1,n], ∃ j ∈ [n,n^2], ∃ z : Vec, z≠0 ∧
      valid z n (3*level s k*F) (Nat.chineseRemainder cp i j).val ∧
      Radix.Band.weight z U V < ((3*level s k*F:ℕ):ℤ)^6 ∧
      ∀ y : ℕ, n=x*y → x≤U → y≤V → poly z n x=0 := by
  obtain ⟨i,l,j,r,rel⟩ := combineFixed cp (side two odd a h w v div) orb
  obtain ⟨z,nz,ok,wt,e⟩ := Radix.Band.capture up vp unitN gap (Nat.chineseRemainder cp i j).val
  exact ⟨i,l,j,r,z,nz,ok,wt,fun y eq u b => e x y eq u b rel⟩
end BitRace.Coupled
