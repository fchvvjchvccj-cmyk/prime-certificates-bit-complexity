import LucasPick
import HiddenLocal

/-! 范数负二。局部域中构造阶翻倍的平方根，避免二次互反律。 -/
namespace LucasLiftTwo
variable {K : Type} [Field K] {a b z i r d : K} {p n L : ℕ}

theorem half (ord : orderOf z=L) (pos : 0<L) (ev : 2 ∣ L) : z^(L/2)= -1 := by
  have h : (z^(L/2))^2=1 := by
    rw [←pow_mul,Nat.div_mul_cancel ev,←ord,pow_orderOf_eq_one]
  rcases sq_eq_one_iff.mp h with h|h
  · have t := orderOf_dvd_of_pow_eq_one h
    rw [ord] at t
    have := Nat.le_of_dvd (by omega : 0<L/2) t
    omega
  · exact h

theorem auxiliary (ord : orderOf z=L) (pos : 0<L) (div : 8 ∣ L) (nz : z≠0) :
    (z^(L/4))^2= -1 ∧ (z^(L/8)+(z^(L/8))⁻¹)^2=2 := by
  have h := half ord pos (by omega)
  have t : (z^(L/4))^2= -1 := by rw [←pow_mul,show L/4*2=L/2 by omega,h]
  refine ⟨t,?_⟩
  have u : (z^(L/8))^4= -1 := by rw [←pow_mul,show L/8*4=L/2 by omega,h]
  generalize hx : z^(L/8)=x at *
  have ne : x≠0 := hx ▸ pow_ne_zero _ nz
  field_simp
  linear_combination u

theorem three [Fact p.Prime] [CharP K p] (two : (2:K)≠0) (th : (3:K)≠0)
    (sq : d^2= -3) (fix : d^p=d) : p ≡ 1 [MOD 3] := by
  let y := (d-1)/2
  have h : y^2+y+1=0 := by unfold y;field_simp;linear_combination sq
  have o : orderOf y=3 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    apply orderOf_eq_prime
    · linear_combination (y-1)*h
    · intro e;rw [e] at h;apply th;linear_combination h
  have yp : y^p=y := by
    have e : (2:K)^p=2 := by
      rw [show (2:K)=1+1 by ring,add_pow_char,one_pow]
    unfold y;rw [div_pow,sub_pow_char,fix,one_pow,e]
  have t : y^(p-1)=1 := by
    have nn : y≠0 := by intro f;rw [f] at h;simp at h
    apply mul_right_cancel₀ nn
    rw [←pow_succ,Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le,yp,one_mul]
  have v := orderOf_dvd_of_pow_eq_one t
  rw [o] at v
  exact ((Nat.modEq_iff_dvd' (Fact.out : p.Prime).one_lt.le).mpr v).symm

theorem double (two : (2:K)≠0) (prod : a*b= -2) (hi : i^2= -1)
    (hr : r^2=2) (ord : orderOf (a/b)=L) (pos : 0<L) (ev : 2 ∣ L) :
    let h := a*i/r
    h^2=a/b ∧ orderOf h=2*L ∧ h^L= -1 := by
  have ab := mul_ne_zero_iff.mp (prod ▸ neg_ne_zero.mpr two : a*b≠0)
  have nr : r≠0 := by intro e;rw [e,zero_pow (by decide)] at hr;exact two hr.symm
  let h := a*i/r
  have sq : h^2=a/b := by
    unfold h;rw [div_pow,mul_pow,hi,hr]
    rw [div_eq_div_iff two ab.2]
    linear_combination -a*prod
  have o : orderOf h=2*L := by
    rw [←BitRace.Coupled.restore (by decide : 0<2) (fun q hq v =>
      (show q=2 from (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp v) ▸ ev),sq,ord]
  exact ⟨sq,o,by rw [←Nat.mul_div_cancel' ev, pow_mul,sq];exact half ord pos ev⟩

theorem classes {h : K} (nz : h ≠ 0) (ord : orderOf h=2*L) (neg : h^L= -1)
    (p1 : 1≤p) (le : p≤n) (shape : ∃ j, n+1=L*(2*j+1))
    (dir : h^p=h ∨ h^p*h= -1) :
    p ≡ 1 [MOD 2*L] ∨ p ≡ n [MOD 2*L] := by
  rcases dir with e|e
  · left;symm;rw [Nat.modEq_iff_dvd' p1,←ord]
    apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel₀ nz
    rw [←pow_succ,Nat.sub_add_cancel p1,e,one_mul]
  obtain ⟨j,r⟩ := shape
  have same : h^n=h^p := by
    apply mul_right_cancel₀ nz
    rw [e,←pow_succ,r,pow_mul,neg,Odd.neg_one_pow (show Odd (2*j+1) from ⟨j,rfl⟩)]
  right;rw [Nat.modEq_iff_dvd' le,←ord]
  apply orderOf_dvd_of_pow_eq_one
  apply mul_right_cancel₀ (pow_ne_zero p nz)
  rw [←pow_add,Nat.sub_add_cancel le,same,one_mul]
end LucasLiftTwo
