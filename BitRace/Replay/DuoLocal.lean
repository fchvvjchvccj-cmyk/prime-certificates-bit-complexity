import BitRace.Replay.DuoCollision
import BitRace.Replay.DuoSlope
import BitRace.Replay.DuoAny

/-! 在同一素幂分量上提升两个周期。低阶会强制相应的整棵余数树为零。
    只要总乘积非零，就能在某一个共同的素因子上读出两个大阶。 -/

namespace BitRace.PlusTrace.Duo.Free
open Batch Finset
variable {R S : Type} [CommRing R] [CommRing S] {x y a : R} {e i j d : ℕ}


variable {P : Type} [Field P] {m : ℕ} {v w : P} {f : R →+* S} {g : S →+* P}

theorem first_large (unit : LocalMap g) (hm : (m:P) ≠ 0) (atM : a^m=1)
    (nz : f (packet (left a) e) ≠ 0) (pos : 0<orderOf ((g (f a))^2)) :
    side e ^ 2 < orderOf ((g (f a))^2) := by
  by_contra! le
  obtain ⟨j,hj,i,hi,eq⟩ := index pos le
  let d := orderOf ((g (f a))^2)
  have h : f a^(2*d)=1 := by
    apply power_one unit _ hm
    · rw [← pow_mul,mul_comm,pow_mul,← map_pow,atM,map_one,one_pow]
    · rw [map_pow,pow_mul,pow_orderOf_eq_one]
  apply nz
  apply map_zero f (single (left a) hi hj)
  have hi' : giant e j=i+d := eq
  rw [map_sub,left,left,EuclidStrip.binary_eq,EuclidStrip.binary_eq,
    map_pow,map_pow,hi',mul_add,pow_add,h,mul_one,sub_self]

theorem second_large (unit : LocalMap g) (hm : (m:P) ≠ 0) (atM : (pair a m).1=2)
    (nz : f (packet (right a) e) ≠ 0) (hw : v*w=1) (ha : v+w=g (f a))
    (pos : 0<orderOf (v^2)) : side e ^ 2 < orderOf (v^2) := by
  by_contra! le
  apply nz
  apply kill f pos le
  apply trace_two unit _ hm
  · rw [right,compose,mul_comm,← compose,← (pair_map f _ _).1,atM,map_ofNat,pair_two]
  · rw [right,(pair_map g _ _).1,← ha,trace_iff hw,pow_mul,pow_orderOf_eq_one]

/-- 从 n 不整除代表元取得一个非零的素幂分量。 -/
theorem component {n : ℕ} (hn : 0<n) {z : ZMod n} (nz : z ≠ 0) :
    ∃ p k, Nat.Prime p ∧ 0<k ∧ ∃ h : p^k ∣ n, ZMod.castHom h (ZMod (p^k)) z ≠ 0 := by
  let : NeZero n := ⟨hn.ne'⟩
  have h : ¬ n ∣ z.val := by
    rw [← ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val]
    exact nz
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at h
  push Not at h
  obtain ⟨p,k,hp,dv,miss⟩ := h
  have hk : 0<k := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,pow_zero] at miss
    exact miss (one_dvd _)
  refine ⟨p,k,hp,hk,dv,?_⟩
  rwa [← ZMod.natCast_zmod_val z,map_natCast,Ne,ZMod.natCast_eq_zero_iff]

end BitRace.PlusTrace.Duo.Free
