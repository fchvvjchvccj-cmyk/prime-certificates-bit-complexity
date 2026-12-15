import BitRace.Replay.DuoTrace

/-! 在 2 附近为相邻两条迹构造交换环恒等式。商在剩余域中等于下标的平方，
    故总迹的阶与特征互素时，迹等于 2 可从模 p 提升到整个模 p^k。 -/

namespace BitRace.PlusTrace.Duo.Free
open Batch Finset
variable {R S : Type} [CommRing R] [CommRing S] {x y a : R} {e i j d : ℕ}


theorem derivative (f : R →+* S) (h : f a=2) (n : ℕ) :
    ∃ A B : R, (pair a n).1-2=(a-2)*A ∧ (pair a n).2-2=(a-2)*B ∧
      f A=(n:S)^2 ∧ f B=((n:S)+1)^2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n=0
    · subst n
      exact ⟨0,1,by simp [pair]⟩
    let m := n/2
    obtain ⟨A,B,l,r,fa,fb⟩ := ih m (by unfold m;omega)
    let u := (pair a m).1
    let v := (pair a m).2
    change u-2=(a-2)*A at l
    change v-2=(a-2)*B at r
    have fu : f u=2 := by
      have z := congrArg f l
      rw [map_sub,map_ofNat,map_mul,map_sub,h,map_ofNat,sub_self,zero_mul] at z
      exact sub_eq_zero.mp z
    have fv : f v=2 := by
      have z := congrArg f r
      rw [map_sub,map_ofNat,map_mul,map_sub,h,map_ofNat,sub_self,zero_mul] at z
      exact sub_eq_zero.mp z
    let L := (u+2)*A
    let C := A*v+2*B-1
    let H := (v+2)*B
    have gl : u^2-2-2=(a-2)*L := by unfold L;linear_combination (u+2)*l
    have gg : u*v-a-2=(a-2)*C := by unfold C;linear_combination v*l+2*r
    have gr : v^2-2-2=(a-2)*H := by unfold H;linear_combination (v+2)*r
    have fc : f C=(2*(m:S)+1)^2 := by
      simp only [C,map_sub,map_add,map_mul,map_ofNat,map_one,fa,fb,fv]
      ring
    rw [pair,ite_eq_right hn]
    dsimp only
    split
    next he =>
      have eq : (n:S)=2*(m:S) := by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using
          congrArg (Nat.cast : ℕ → S) (show n=2*m by unfold m;omega)
      refine ⟨L,C,gl,gg,?_,by rw [eq,fc]⟩
      simp only [L,map_add,map_mul,map_ofNat,fu,fa,eq]
      ring
    next he =>
      have eq : (n:S)=2*(m:S)+1 := by
        simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
          congrArg (Nat.cast : ℕ → S) (show n=2*m+1 by unfold m;omega)
      refine ⟨C,H,gg,gr,by rw [eq,fc],?_⟩
      simp only [H,map_add,map_mul,map_ofNat,fv,fb,eq]
      ring

variable {P : Type} [Field P] {m : ℕ}

/-- 使用剩余域映射表达单位，后续只需在一个选出的素幂分量工作。 -/
def LocalMap (f : R →+* P) := ∀ z : R, f z ≠ 0 → IsUnit z

theorem power_one {f : R →+* P} (unit : LocalMap f) (ha : f a=1)
    (hm : (m:P) ≠ 0) (atM : a^m=1) : a=1 := by
  have u : IsUnit (∑ i ∈ Finset.range m, a^i) := by
    apply unit
    simpa only [map_sum,map_pow,ha,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] using hm
  apply sub_eq_zero.mp
  apply u.mul_left_cancel
  rw [geom_sum_mul,atM,mul_zero,sub_self]

theorem trace_two {f : R →+* P} (unit : LocalMap f) (ha : f a=2)
    (hm : (m:P) ≠ 0) (atM : (pair a m).1=2) : a=2 := by
  obtain ⟨A,_,eq,_,fa,_⟩ := derivative f ha m
  have u := unit A (by rw [fa];exact pow_ne_zero _ hm)
  apply sub_eq_zero.mp
  apply u.mul_right_cancel
  rw [← eq,atM,sub_self,zero_mul]

theorem local_cast {p k : ℕ} (hp : p.Prime) (f : ZMod (p^k) →+* P) (z : (p:P)=0) :
    LocalMap f := by
  intro y nonzero
  have : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val y, ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨u,h⟩
  apply nonzero
  rw [← ZMod.natCast_zmod_val y,map_natCast,h,Nat.cast_mul,z,zero_mul]

end BitRace.PlusTrace.Duo.Free
