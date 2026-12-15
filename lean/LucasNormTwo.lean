import LucasLiftTwo
/-! 同一局部素因子的两个模方向。输入只含两个标量。 -/
namespace LucasNormTwo
open LucasLiftTwo BitRace.Hidden
variable {K : Type} [Field K] {d a b U V : K} {n p L : ℕ}

theorem trace (two : (2:K)≠0) (sq : d^2=3) (norm : U^2-3*V^2= -2) :
    let a := U+V*d
    let b := U-V*d
    a*b= -2 ∧ a/b*(b/a)=1 ∧ a/b+b/a= -2*U^2-2 := by
  let a := U+V*d
  let b := U-V*d
  have h : a*b= -2 := by unfold a b;linear_combination norm - V^2*sq
  obtain ⟨na,nb⟩ := mul_ne_zero_iff.mp (h ▸ neg_ne_zero.mpr two : a*b≠0)
  change a*b= -2 ∧ a/b*(b/a)=1 ∧ a/b+b/a= -2*U^2-2
  refine ⟨h,by field_simp,?_⟩
  apply mul_right_cancel₀ (mul_ne_zero na nb)
  rw [add_mul,show a/b*(a*b)=a^2 by field_simp,show b/a*(a*b)=b^2 by field_simp,h]
  unfold a b;linear_combination 2*V^2*sq - 2*norm

theorem fixed [Fact p.Prime] [CharP K p] (two : (2:K)≠0) (th : (3:K)≠0)
    (prod : a*b= -2) (sq : d^2=3)
    (dir : (a^p=a ∧ b^p=b ∧ d^p=d) ∨ (a^p=b ∧ b^p=a ∧ d^p= -d))
    (ord : orderOf (a/b)=L) (pos : 0<L) (eight : 8 ∣ L)
    (le : p≤n) (shape : ∃ j, n+1=L*(2*j+1)) :
    p ≡ 1 [MOD 3] ∧ (p ≡ 1 [MOD 2*L] ∨ p ≡ n [MOD 2*L]) := by
  obtain ⟨na,nb⟩ := mul_ne_zero_iff.mp (prod ▸ neg_ne_zero.mpr two : a*b≠0)
  let z := a/b
  let i := z^(L/4)
  let r := z^(L/8)+(z^(L/8))⁻¹
  have nz : z≠0 := div_ne_zero na nb
  obtain ⟨hi,hr⟩ := auxiliary ord pos eight nz
  change i^2= -1 at hi
  change r^2=2 at hr
  have ni : i≠0 := by intro e;rw [e,zero_pow (by decide)] at hi;simp at hi
  have nr : r≠0 := by intro e;rw [e,zero_pow (by decide)] at hr;exact two hr.symm
  let h := a*i/r
  obtain ⟨_,oh,neg⟩ := double two prod hi hr ord pos (by omega)
  have hd : (i*d)^2= -3 := by rw [mul_pow,hi,sq];ring
  suffices g : (i*d)^p=i*d ∧ (h^p=h ∨ h^p*h= -1) from
    ⟨three two th hd g.1,classes (div_ne_zero (mul_ne_zero na ni) nr) oh neg
      (Fact.out : p.Prime).one_lt.le le shape g.2⟩
  rcases dir with ⟨ha,hb,hδ⟩|⟨ha,hb,hδ⟩
  · have f : z^p=z := by unfold z;rw [div_pow,ha,hb]
    have u : i^p=i := by unfold i;rw [pow_right_comm,f]
    have v : r^p=r := by unfold r;rw [add_pow_char,inv_pow,pow_right_comm,f]
    refine ⟨by rw [mul_pow,u,hδ],.inl ?_⟩
    unfold h;rw [div_pow,mul_pow,ha,u,v]
  · have f : z^p=z⁻¹ := by unfold z;rw [div_pow,ha,hb,inv_div]
    have u : i^p= -i := by
      have g : i^p=i⁻¹ := by unfold i;rw [pow_right_comm,f,inv_pow]
      rw [g,inv_eq_of_mul_eq_one_right (show i*(-i)=1 by linear_combination -hi)]
    have v : r^p=r := by unfold r;rw [add_pow_char,inv_pow,pow_right_comm,f,inv_pow,inv_inv,add_comm]
    refine ⟨by rw [mul_pow,u,hδ,neg_mul_neg],.inr ?_⟩
    unfold h;rw [div_pow,mul_pow,ha,u,v,div_mul_div_comm,←pow_two r,hr,div_eq_iff two]
    linear_combination -a*b*hi + prod

theorem localDir [Fact p.Prime] [CharP K p] (two : (2:K)≠0) (th : (3:K)≠0)
    (fu : U^p=U) (fv : V^p=V) (sq : d^2=3) (norm : U^2-3*V^2= -2)
    (ord : orderOf ((U+V*d)/(U-V*d))=L) (pos : 0<L) (eight : 8 ∣ L)
    (le : p≤n) (con : n ≡ 1 [MOD 3]) (cp : Nat.Coprime 3 L)
    (shape : ∃ j, n+1=L*(2*j+1)) :
    p ≡ 1 [MOD 6*L] ∨ p ≡ n [MOD 6*L] := by
  have eq : (d^p)^2=d^2 := by
    rw [pow_right_comm,sq,show (3:K)=1+1+1 by ring,add_pow_char,add_pow_char,one_pow]
  have dir := fixed two th (trace two sq norm).1 sq (p:=p) (by
    rw [add_pow_char,sub_pow_char,mul_pow,fu,fv]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · left;simp [e]
    · right;simp [e,sub_eq_add_neg]) ord pos eight le shape
  have t := (by decide : Nat.Coprime 3 2).mul_right cp
  rw [show 6*L=3*(2*L) by ring]
  exact dir.2.imp (fun a => (Nat.modEq_and_modEq_iff_modEq_mul t).mp ⟨dir.1,a⟩)
    (fun a => (Nat.modEq_and_modEq_iff_modEq_mul t).mp ⟨dir.1.trans con.symm,a⟩)
end LucasNormTwo
