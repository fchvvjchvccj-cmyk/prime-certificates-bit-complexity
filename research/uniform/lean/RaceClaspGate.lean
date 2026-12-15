import RaceClasp

/-! 二次代数的符号接线与有向互补因子。 -/
namespace BitRace.Thirteen
variable {R : Type*} [CommRing R]
variable {n p P H c d i t q m : ℕ}

def low (u : R) := 3*u-11
def high (u : R) := -2-3*u

theorem quad {u : R} (hu : u^2=3*u+1) :
    low u*high u=13 ∧ low u*u^2=high u ∧
    (high u^2-low u^2)^2=19773 := by
  unfold low high
  refine ⟨?_,?_,?_⟩
  · linear_combination -9*hu
  · linear_combination (3*u-2)*hu
  · ring_nf
    linear_combination 6084*hu

theorem quadTop {u : R} (hu : u^2=3*u+1) (mn : n=2*m+1)
    (test : low u^m=u ∨ low u^m= -u) (norm : (13:R)^m= -1) :
    low u^n=high u ∧ low u^((n+1)*m)= -1 ∧ low u^((n+1)*(2*m))=1 := by
  have a : low u^n=high u := by
    rw [mn,pow_succ,mul_comm 2 m,pow_mul,mul_comm]
    rcases test with h|h <;> rw [h] <;> simpa using (quad hu).2.1
  have b : low u^((n+1)*m)= -1 := by
    rw [pow_mul,pow_succ',a,(quad hu).1,norm]
  exact ⟨a,b,by rw [show (n+1)*(2*m)=(n+1)*m*2 by ring,pow_mul,b];ring⟩

theorem quadMiss {u : R} (hu : u^2=3*u+1) (unit : (19773:R)≠0)
    (top : low u^n=high u) (nc : n=1+3*P*c)
    (drop : (13:R)^(3*P)≠1) :
    ¬orderOf (low u) ∣ (n+1)*(3*P) ∧ ¬orderOf (low u) ∣ 2*(n-1) := by
  constructor
  · intro h
    apply drop
    simpa only [pow_mul,pow_succ',top,(quad hu).1] using orderOf_dvd_iff_pow_eq_one.mp h
  · intro hd
    have hd' : orderOf (low u) ∣ 2*(n-1)/1 := by simpa using hd
    refine miss (l:=n) (r:=1) (k:=2) (A:=high u) (B:=low u) top (pow_one _) ?_ ?_ hd'
    · intro he
      have z := (quad hu).2.2
      rw [he,sub_self,zero_pow (by decide)] at z
      exact unit z.symm
    · have : 1≤n := by omega
      omega

theorem chooseSide {a M : ℕ} (fac : n=p*q)
    (one : p ≡ 1 [MOD M] ∨ p ≡ n [MOD M])
    (cp : n.Coprime M) (sub : a ∣ M) (pos : 1<p) (large : 1<q)
    (base : n ≡ 1 [MOD a]) :
    ∃ x y : ℕ, 1<x ∧ 1<y ∧ n=x*y ∧ x ≡ 1 [MOD M] ∧ y ≡ 1 [MOD a] := by
  rcases one with h|h
  · refine ⟨p,q,pos,large,fac,h,?_⟩
    rw [fac] at base
    simpa using ((h.of_dvd sub).mul_right q).symm.trans base
  · have po := cp.of_dvd_left (show p ∣ n from ⟨q,fac⟩)
    have t : p*q ≡ p*1 [MOD M] := by rw [←fac,mul_one];exact h.symm
    exact ⟨q,p,large,pos,fac.trans (mul_comm _ _),
      Nat.ModEq.cancel_left_of_coprime po.symm.gcd_eq_one t,(h.of_dvd sub).trans base⟩

theorem conclude {B : ℕ} (ph : P=2*H) (pp : 4≤P)
    (main : n=1+3*P*c) (cn : c ≡ 1 [MOD 2*P])
    (ep : i ≡ 1 [MOD 2*P]) (fp : t ≡ 1 [MOD H])
    (ef : B ≤ i) (ff : H < t) (dv : t ∣ n+1)
    (cap : 9*n≤2*P^5*(P+1)^2) (bound : 3*n≤P^4*B^2)
    (pr : p.Prime) (pn : p ∣ n) (cp : n.Coprime (2*P*i*t))
    (base : n ≡ 1 [MOD P*i])
    (one : p ≡ 1 [MOD 2*P*i*t] ∨ p ≡ n [MOD 2*P*i*t]) : n.Prime := by
  obtain ⟨y,fac⟩ := pn
  by_cases eq : y=1
  · rwa [fac,eq,mul_one]
  have ly : 1<y := by
    by_contra! h
    rw [show y=0 by omega,mul_zero] at fac
    omega
  obtain ⟨x,z,hx,hz,eqn,ox,oz⟩ := chooseSide fac one cp
    (show P*i ∣ 2*P*i*t from ⟨2*t,by ring⟩) pr.one_lt ly base
  obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' hx.le).mp ox.symm
  obtain ⟨s,hs⟩ := (Nat.modEq_iff_dvd' hz.le).mp oz.symm
  have rp : 0<r := by by_contra! h;rw [show r=0 by omega,mul_zero] at hr;omega
  have sp : 0<s := by by_contra! h;rw [show s=0 by omega,mul_zero] at hs;omega
  exact (clasp ph pp main cn ep fp ef ff rp sp
    (by rw [←hr,←hs,show 1+(x-1)=x by omega,show 1+(z-1)=z by omega];exact eqn)
    dv cap bound).elim
end BitRace.Thirteen
