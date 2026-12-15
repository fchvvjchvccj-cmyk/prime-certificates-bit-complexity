import RaceDuoPack
import RaceDuoRoot

/-! 从两系数的实际输入到素性。二次商环在两个根上分别求值。 -/
namespace BitRace.Duo

theorem certified {n m D s : ℕ} (big : 1<n) (odd : Odd n)
    (ms : m=2^(s+1)) (mp : 4 ≤ m)
    (shape : ∃ t : ℕ, n=1+m*(2*t+1)) (side : Odd D)
    (dk : D ∣ (n+1)/2) (z : ZMod D) (aux : z^(2^s)= -1)
    (d a b : ZMod n) (ne : IsUnit a)
    (top : (liftBit d (a,b) D).1=0)
    (norm : (a^2+d*b^2)^(2^s)= -1)
    (cap : 5*n<2*((n-1)/m%m)*m^4) : n.Prime := by
  obtain ⟨t,ht⟩ := shape
  have me : m=2*2^s := by rw [ms,pow_succ']
  have hv : m%2=0 := by omega
  have res : n ≡ 1+m [MOD 2*m] := by
    rw [show n=1+m+2*m*t by rw [ht];ring]
    simp [Nat.ModEq]
  let k := (n+1)/2
  have km : n+1=2*k := by unfold k;obtain ⟨i,h⟩ := odd;omega
  have e : 2 ∣ 2^s := dvd_pow_self _ (by intro h;rw [h,pow_zero] at me;omega)
  obtain ⟨l,hl⟩ := e
  have ko : Odd k := by
    refine ⟨l*(2*t+1),?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0<2 by decide)
    rw [←km,ht,me,hl]
    ring
  obtain ⟨u,hu⟩ := Nat.odd_mul.mpr (show Odd (2*t+1) ∧ Odd k from ⟨⟨t,rfl⟩,ko⟩)
  have split : n^2-1=2^(s+2)*(2*u+1) := by
    rw [←hu,show 2^(s+2)=2*m by rw [ms,pow_succ' 2 (s+1)],
      show 2*m*((2*t+1)*k)=m*(2*t+1)*(2*k) by ring,←km]
    rw [ht];apply Nat.sub_eq_of_eq_add;ring
  obtain ⟨r,pr,dv⟩ := Nat.exists_prime_and_dvd big.ne'
  let : Fact r.Prime := ⟨pr⟩
  let K := AlgebraicClosure (ZMod r)
  let g : ZMod n →+* K := (algebraMap (ZMod r) K).comp (ZMod.castHom dv (ZMod r))
  obtain ⟨v,vs⟩ := IsAlgClosed.exists_pow_nat_eq (-g d) (by decide : 0<2)
  have nn : (-1:K)≠1 := by
    intro q
    have h : (2:K)=0 := by linear_combination -q
    have er : r ∣ 2 := (CharP.cast_eq_zero_iff K r 2).mp (by simpa using h)
    exact odd.not_two_dvd_nat (((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp er) ▸ dv)
  let x := g a+g b*v
  let y := g a-g b*v
  have neg : (x*y)^(2^s)= -1 := by
    have eq : x*y=g (a^2+d*b^2) := by
      unfold x y
      rw [←sq_sub_sq,mul_pow,vs,map_add,map_mul,map_pow,map_pow]
      ring
    rw [eq,←map_pow,norm,map_neg,map_one]
  have nz : x*y≠0 := by
    intro h
    rw [h,zero_pow (by positivity)] at neg
    exact neg_ne_zero.mpr one_ne_zero neg.symm
  have nt : (x*y)^((n-1)/2)= -1 := by
    rw [ht,Nat.add_sub_cancel_left,me,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2),pow_mul,neg]
    exact (show Odd (2*t+1) from ⟨t,rfl⟩).neg_one_pow
  have fixed (c : ZMod n) : (g c)^r=g c := by simp [g,←map_pow,ZMod.pow_card]
  apply packPrime (x:=x) (y:=y) big odd pr dv ms mp hv res side z aux k u km dk ko split nn
    (right_ne_zero_of_mul nz) (left_ne_zero_of_mul nz) _ _ nt _ cap
  · have a1 := atRoot g d (a,b) v vs D
    have a2 := atRoot g d (a,b) (-v) (by rw [neg_sq,vs]) D
    simp only [top,map_zero,zero_add,mul_neg,←sub_eq_add_neg] at a1 a2
    exact a1.trans (by rw [show y^D= _ from a2,zero_sub,neg_neg])
  · intro h
    apply (ne.map g).ne_zero
    unfold x y at h
    apply (mul_eq_zero.mp (show (2:K)*g a=0 by linear_combination h)).resolve_left
    intro he
    exact nn (by linear_combination -he)
  · unfold x y
    rw [add_pow_char,mul_pow,fixed,fixed]
    rcases twin v (by rw [vs,←map_neg,fixed]) with h|h
    · left;rw [h]
    · right;rw [h];ring

end BitRace.Duo
