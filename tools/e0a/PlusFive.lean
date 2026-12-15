import PlusQuot
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! 固定种子命中由二次互反律保证，合数端仅依赖证书等式。 -/
namespace BitRace.Plus

theorem seed {n H m : ℕ} (h : H=3*4^(m+1)) (shape : n+H^2=H^4+1)
    (p : n.Prime) : (5:ZMod n)^(n/2)= -1 := by
  have : Fact n.Prime := ⟨p⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have b : (H:ZMod 5)^2=4 := by
    rw [h];push_cast
    rw [mul_pow,←pow_mul,mul_comm (m+1),pow_mul,show (4:ZMod 5)^2=1 by decide,one_pow,mul_one]
    decide
  have e := congrArg (fun i : ℕ => (i:ZMod 5)) shape
  push_cast at e
  rw [show (H:ZMod 5)^4=((H:ZMod 5)^2)^2 by ring,b] at e
  have c : (n:ZMod 5)=3 := by
    rw [←add_left_inj (4:ZMod 5),e]
    decide
  have q : n≠2 := by intro eq;rw [eq] at c;norm_num at c;revert c;decide
  have z : legendreSym n (5:ℕ)= -1 := by
    rw [legendreSym.quadratic_reciprocity_one_mod_four (by decide) q,legendreSym.eq_neg_one_iff',c]
    rintro ⟨x,hx⟩
    exact (show ∀ x : ZMod 5, (3:ZMod 5)≠x*x by decide) x hx
  have t := legendreSym.eq_pow n (5:ℕ)
  rw [z] at t
  push_cast at t
  exact t.symm

theorem generate {n H m : ℕ} (h : H=3*4^(m+1)) (shape : n+H^2=H^4+1)
    (p : n.Prime) : (((5:ZMod n)^(H^3-H))^(4^m))^6= -1 := by
  have l : 1≤H := by rw [h]; have := pow_pos (by decide : 0<4) (m+1);omega
  have u : H^3-H+H=H^3 := Nat.sub_add_cancel (Nat.le_self_pow (by decide) _)
  have v : n=(H^3-H)*4^m*6*2+1 := by
    have a : H=4^m*6*2 := by rw [h,pow_succ];ring
    nlinarith [congrArg (· *H) u,congrArg ((H^3-H)*·) a]
  rw [←pow_mul,←pow_mul,←mul_assoc,show (H^3-H)*4^m*6=n/2 by omega]
  exact seed h shape p

theorem sixValues {R : Type*} [CommRing R] [IsDomain R] {h v : R}
    (e : h^4+1=h^2) (hit : v^6= -1) :
    v=h ∨ v= -h ∨ v=h^3 ∨ v= -(h^3) ∨ v=h^3-h ∨ v= -(h^3-h) := by
  have a : h^6= -1 := by linear_combination (h^2+1)*e
  have b : (h^3-h)^2=1-h^2 := by linear_combination a-2*e
  have f : (v^2-h^2)*(v^2-(h^3)^2)*(v^2-(h^3-h)^2)=0 := by
    rw [b,←pow_mul,show 3*2=6 by decide,a]
    linear_combination hit-(v^2+1)*e
  simp only [mul_eq_zero,sub_eq_zero,sq_eq_sq_iff_eq_or_eq_neg] at f
  tauto
end BitRace.Plus
