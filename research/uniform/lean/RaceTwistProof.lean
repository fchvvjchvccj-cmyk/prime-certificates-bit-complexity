import RaceTwistCarry

/-! 只需在小环中排除一个平方剩余。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Twist
open Quartic

theorem prime {n j r : ℕ} {A B : ℤ} (two : 2≤n) (odd : n%2=1)
    (f : 3 ∣ n-1) (h : 7^(j+1) ∣ n+1) (z : ZMod n) (v : check z j=0)
    (a : 1≤A) (b : 1≤B) (big : 40*A^2+10*A*B<6*(7:ℤ)^(j+1))
    (form : 3*(n:ℤ)=A*(6*7^(j+1))^3+B*(6*7^(j+1))-3)
    (nc : ∀ y : ZMod r, y^2*(y-B)≠9*A)
    (ns : ∀ x : ZMod r, x^2≠(B:ZMod r)^2+12*A*(6*7^(j+1))) : n.Prime := by
  by_contra bad
  obtain ⟨u,hu,_,dv,_⟩ := shape two (lift two odd f h z v) h
    ((by decide : Nat.Coprime 6 7).pow_right _) bad
  apply exclude (u:=u) a b big _ form (by omega) (by exact_mod_cast dv)
  · intro x e
    exact ns x (by exact_mod_cast congrArg (fun y : ℤ => (y:ZMod r)) e)
  · intro x e
    exact nc x (by exact_mod_cast congrArg (fun y : ℤ => (y:ZMod r)) e)

end BitRace.OrbitEnd.Joint.SumGate.Twist
