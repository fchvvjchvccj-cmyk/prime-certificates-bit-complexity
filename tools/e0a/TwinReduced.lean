import TwinCarry

/-! 完整二部只约束坏分支，实际投影可丢掉部分二部。 -/
namespace BitRace.TwinTrace
open BitRace.Hidden BitRace.Recover

theorem reduced {n a s H r : ℕ} (rp : r.Prime) (ro : r%2=1)
    (split : n+1=2^s*((4*r-3)*r)) (pos : 1<n) (fac : 2^s=2^(a+2)*H)
    (hp : 0<H) (large : 4*H≤r) (hd : 2*H ∣ r-1) (t : ZMod n)
    (test : D (D t (2^a)) (2*r-1) = -D t (2^a))
    (unit : IsUnit (D t (2^a))) : n.Prime := by
  have : NeZero n := ⟨by omega⟩
  have pr := rp.one_lt
  let x := D t (2^a)
  have eq : D x (1*r)*D x (r-1)=0 := by
    rw [one_mul,mul_comm,show D x r = D x (r-1+1) by rw [Nat.sub_add_cancel (by omega : 1≤r)]]
    rw [← consecutive,show 2*(r-1)+1=2*r-1 by omega,test]
    exact neg_add_cancel _
  have u : IsUnit (D x 1) := unit
  obtain ⟨j,hj⟩ := hd
  have kd : 2^s ∣ 2*(2^a*(r-1)) := ⟨j,by rw [hj,fac];ring⟩
  have o : ((4*r-3)*r)%2=1 := by rw [Nat.mul_mod,ro]; omega
  have hc : (4*r-3)*r=2*((4*r-3)*r/2)+1 := by omega
  have big : 4≤2^(a+2) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ a+2)
  have high : 4≤2^s := by nlinarith
  obtain ⟨p,pp,⟨q,hq⟩,signs⟩ := choose pos high (split.trans (congrArg (2^s*·) hc)) rp kd t eq u
  by_cases one : q=1
  · rwa [hq,one,mul_one]
  have pq : 1<q := by
    have zq : q ≠ 0 := by intro e; rw [e,mul_zero] at hq; omega
    omega
  have e : n+1=2^(a+2)*r*(H*(4*r-3)) := by rw [split,fac];ring
  obtain ⟨v,gt,lt,d,hit⟩ := complementary hq pp.one_lt pq (show 2^(a+2)*r ∣ n+1 from ⟨_,e⟩) signs
  exact (noGrid pr hp big large e v gt lt d hit).elim

theorem fullPart {r d k l : ℕ} (pd : 0<d) (pr : 0<r) (q : r*k=d*l) :
    ¬ d ∣ k ↔ ¬ r ∣ l := by
  constructor
  · rintro ne ⟨m,hm⟩
    exact ne ⟨m,Nat.eq_of_mul_eq_mul_left (by omega : 0<r) (by rw [q,hm];ring)⟩
  · rintro ne ⟨m,hm⟩
    exact ne ⟨m,Nat.eq_of_mul_eq_mul_left (by omega : 0<d) (by rw [← q,hm];ring)⟩

theorem count (r S F : ℕ) :
    F*(S*r)-F*S=F*S*(r-1) := by rw [← mul_assoc,Nat.mul_sub,mul_one]

end BitRace.TwinTrace
