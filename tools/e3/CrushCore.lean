import Mathlib

namespace BitRace.Crush
variable {n P C D x y q e d : ℕ}

theorem inherits (hc : 0 < C)
    (pr : ∀ p : ℕ, p.Prime → p ∣ C → p ≡ 1 [MOD P]) (dv : e ∣ C) : e ≡ 1 [MOD P] := by
  induction e using Nat.recOnMul with
  | zero => simp at dv;omega
  | one => rfl
  | prime p hp => exact pr p hp dv
  | mul a b ia ib =>
    simpa using (ia ((dvd_mul_right a b).trans dv)).mul (ib ((dvd_mul_left b a).trans dv))

theorem oriented (eq : n=q*y) (hq : 1 < q) (hy : 1 < y)
    (co : e.Coprime d) (en : e ∣ n-1) (dn : d ∣ n+1)
    (a : e ∣ q-1) (b : d ∣ q-1 ∨ d ∣ q+1) :
    ∃ X Y : ℕ, n=X*Y ∧ 1<X ∧ 1<Y ∧ e*d ∣ X-1 ∧ e ∣ Y-1 := by
  have k := Nat.dvd_sub en (dvd_mul_of_dvd_left a y)
  rw [eq, Nat.sub_mul,one_mul, show q*y-1-(q*y-y)=y-1 by
    have := Nat.mul_le_mul_right y hq.le; rw [one_mul] at this;omega] at k
  rcases b with pos|neg
  · exact ⟨q,y,eq,hq,hy,co.mul_dvd_of_dvd_of_dvd a pos,k⟩
  have t := Nat.dvd_sub (dvd_mul_of_dvd_left neg y) dn
  rw [eq,add_mul,one_mul,show q*y+y-(q*y+1)=y-1 by omega] at t
  exact ⟨y,q,eq.trans (mul_comm _ _),hy,hq,co.mul_dvd_of_dvd_of_dvd k t,a⟩

theorem compress (eq : n=x*y) (hx : 1<x) (hy : 1<y)
    (ex : e*d ∣ x-1) (ey : e ∣ y-1)
    (ec : e ≡ 1 [MOD P]) (dc : d ≡ 1 [MOD P]) :
    ∃ r s : ℕ, 0<r ∧ 0<s ∧ x=1+e*d*r ∧ y=1+e*s ∧
      (1+r)*(1+s) ≡ n [MOD P] ∧ (1+r)*(1+s) ≤ 4*(r*s) ∧ e^2*d*(r*s)<n := by
  obtain ⟨r,hr⟩ := ex
  obtain ⟨s,hs⟩ := ey
  have u : x=1+e*d*r := by omega
  have v : y=1+e*s := by omega
  have i : 0<r := Nat.pos_of_mul_pos_left (by omega : 0<e*d*r)
  have j : 0<s := Nat.pos_of_mul_pos_left (by omega : 0<e*s)
  refine ⟨r,s,i,j,u,v,?_,?_,?_⟩
  · rw [eq,u,v]
    symm
    simpa using ((Nat.ModEq.refl (n:=P) 1).add ((ec.mul dc).mul_right r)).mul
      ((Nat.ModEq.refl 1).add (ec.mul_right s))
  · have l := Nat.mul_le_mul (by omega : 1+r ≤ 2*r) (by omega : 1+s ≤ 2*s)
    nlinarith
  · rw [eq,u,v]
    ring_nf
    omega

theorem exclude {z : ℕ} (eq : n=x*y) (hx : 1<x) (hy : 1<y)
    (ex : e*d ∣ x-1) (ey : e ∣ y-1)
    (ec : e ≡ 1 [MOD P]) (dc : d ≡ 1 [MOD P])
    (small : z < P) (zp : z.Prime) (zn : n ≡ z [MOD P])
    (size : 4*n ≤ P*e^2*d) : False := by
  obtain ⟨r,s,i,j,_,_,res,k,l⟩ := compress eq hx hy ex ey ec dc
  have t : 0 < e^2*d := by
    have hn : 0<n := by nlinarith
    by_contra! h
    rw [mul_assoc P,show e^2*d=0 by omega,mul_zero] at size
    omega
  have low : (1+r)*(1+s) < P := by
    apply (Nat.mul_lt_mul_left t).mp
    have g := Nat.mul_le_mul_left (e^2*d) k
    nlinarith
  have a := (res.trans zn).eq_of_lt_of_lt low small
  rcases zp.eq_one_or_self_of_dvd (1+r) ⟨1+s,a.symm⟩ with g|g
  · omega
  · nlinarith

end BitRace.Crush
