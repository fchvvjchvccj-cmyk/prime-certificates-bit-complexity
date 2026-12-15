import TwinLift

/-! 两个可直接检验的素性充分条件。 -/
namespace BitRace.TwinTrace
open BitRace.Hidden

theorem family {n a r : ℕ} (rp : r.Prime) (ro : r%2=1)
    (split : n+1=2^(a+2)*((4*r-3)*r)) :
    1<n ∧ 4 ≤ 2^(a+2) ∧ n+1<(2^(a+2)*r)*(2^(a+2)*r) ∧
    2^(a+2)*r ∣ n+1 ∧ ∃ c, (4*r-3)*r=2*c+1 := by
  have big : 4 ≤ 2^(a+2) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ a+2)
  have pr := rp.one_lt
  have h : 1≤(4*r-3)*r := by exact Nat.mul_pos (by omega) (by omega)
  refine ⟨by nlinarith,big,?_,?_,?_⟩
  · rw [split, mul_comm (4*r-3), ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by have := Nat.mul_le_mul_right r big; omega) (by positivity)
  · rw [split,mul_comm (4*r-3),← mul_assoc]
    exact dvd_mul_right _ _
  · have o : ((4*r-3)*r)%2=1 := by rw [Nat.mul_mod,ro]; omega
    exact ⟨(4*r-3)*r/2,by omega⟩

theorem direct {n a r : ℕ} (rp : r.Prime) (ro : r%2=1)
    (split : n+1=2^(a+2)*((4*r-3)*r)) (t : ZMod n)
    (test : D (D (D t (2^a)) (2*r-1)) (2*(2*r-1)+1) = -D t (2^a))
    (unit : IsUnit ((D (D t (2^a)) (2*r-1)^2-2)^2+D t (2^a)^2-4)) :
    n.Prime := by
  obtain ⟨pos,big,bd,dv,c,hc⟩ := family rp ro split
  have : NeZero n := ⟨by omega⟩
  let x := D t (2^a)
  let m := 2*r-1
  let S := 4*r-3
  have pr := rp.one_lt
  have g := congruences x m (2*m+1) m (by unfold m; omega)
  have e : m*(2*m+1)=2*(S*r)+1 := by
    have h : m+1=2*r := by unfold m; omega
    have w : S+1=2*m := by unfold S m; omega
    nlinarith
  have eq : D x (S*r)*D x (S*r+1)=0 := by
    rw [← consecutive,← e,← g.2.1,test]
    exact neg_add_cancel _
  have u : IsUnit (D x S) := by
    change IsUnit ((D x m ^2-2)^2+x^2-4) at unit
    rw [g.2.2,show 2*m-1=S by unfold m S; omega] at unit
    exact isUnit_of_mul_isUnit_left unit
  have kd : 2^(a+2) ∣ 2*(2^a*(S*r+1)) := by
    change S*r=2*c+1 at hc
    exact ⟨c+1,by rw [hc]; ring⟩
  exact sizePrime bd dv (choose pos big (split.trans (congrArg (2^(a+2)*·) hc)) rp kd t eq u) pos

theorem short {n a r : ℕ} (rp : r.Prime) (ro : r%2=1)
    (split : n+1=2^(a+2)*((4*r-3)*r)) (t : ZMod n)
    (test : D (D t (2^a)) (2*r-1) = -D t (2^a))
    (unit : IsUnit (D t (2^a))) : n.Prime := by
  obtain ⟨pos,big,bd,dv,c,hc⟩ := family rp ro split
  have : NeZero n := ⟨by omega⟩
  have pr := rp.one_lt
  let x := D t (2^a)
  have eq : D x (1*r)*D x (r-1)=0 := by
    rw [one_mul,mul_comm,show D x r = D x (r-1+1) by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]]
    rw [← consecutive,show 2*(r-1)+1=2*r-1 by omega,test]
    exact neg_add_cancel _
  have u : IsUnit (D x 1) := unit
  have kd : 2^(a+2) ∣ 2*(2^a*(r-1)) := ⟨r/2,by rw [show r-1=2*(r/2) by omega];ring⟩
  exact sizePrime bd dv (choose pos big (split.trans (congrArg (2^(a+2)*·) hc)) rp kd t eq u) pos

end BitRace.TwinTrace
