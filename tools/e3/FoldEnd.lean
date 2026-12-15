import tools.e3.FoldOrder
import tools.e3.FoldSize
namespace BitRace.Fold

theorem product {n P e q : ℕ} (big : 1<n) (pr : q.Prime) (dv : q ∣ n)
    (bad : ¬ n.Prime) (dq : P*e ∣ q-1) (dn : P*e ∣ n-1) :
    ∃ r s : ℕ, 1 ≤ r ∧ r ≤ s ∧ n=(1+P*e*r)*(1+P*e*s) := by
  obtain ⟨y,eq⟩ := dv
  have hy : 1<y := by
    by_contra! le
    interval_cases y
    · simp at eq;omega
    · simp at eq; exact bad (eq.symm ▸ pr)
  have hq := pr.one_lt
  have k := Nat.dvd_sub dn (dvd_mul_of_dvd_left dq y)
  rw [eq, Nat.sub_mul,one_mul, show q*y-1-(q*y-y)=y-1 by
    have := Nat.mul_le_mul_right y hq.le; rw [one_mul] at this;omega] at k
  obtain ⟨r,a⟩ := dq
  obtain ⟨s,b⟩ := k
  have i : 0<r := Nat.pos_of_mul_pos_left (by omega : 0<P*e*r)
  have j : 0<s := Nat.pos_of_mul_pos_left (by omega : 0<P*e*s)
  rw [show q=1+P*e*r by omega,show y=1+P*e*s by omega] at eq
  rcases le_total r s with l|l
  · exact ⟨r,s,i,l,eq⟩
  exact ⟨s,r,j,l,eq.trans (mul_comm _ _)⟩

set_option maxHeartbeats 1800000
theorem gate {n C j t B m θ z : ℕ} (big : 1<n) (cb : 1<C) (pp : 32 ≤ 2^j)
    (ac : n=1+2^j*C) (aux : C=1+2^j*t)
    (main : (3:ZMod n)^((n-1)/2)= -1) (miss : (3:ZMod n)^C≠3)
    (neg : (3:ZMod C)^((C-1)/2)= -1)
    (rough : ∀ e : ℕ, 1<e → e ∣ C → e ≡ 1 [MOD 2^j] → B ≤ e)
    (le : 64*n ≤ (2^j)^4*B^2) (le' : 4096*n^2 ≤ (2^j)^13)
    (th : 2*θ=2^j+2) (lo : 2^j ≤ 4*m) (hi : 4*m ≤ 3*2^j)
    (digits : t=θ+2^j*m+(2^j)^2*z) : n.Prime := by
  have ev : Even (2^j : ℕ) := even_iff_two_dvd.mpr
    (dvd_pow_self _ (by intro h;rw [h,pow_zero] at pp;omega))
  have odd : Odd n := by rw [ac,add_comm];exact (ev.mul_right C).add_one
  have oc : Odd C := by rw [aux,add_comm];exact (ev.mul_right t).add_one
  obtain ⟨q,e,pr,dv,ee,ec,en,dq,dn⟩ := power big cb odd oc ac aux main miss neg
  by_contra bad
  obtain ⟨r,s,rp,ord,prod⟩ := product big pr dv bad dq dn
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' ee.le).mp en.symm
  have kp : 0<k := Nat.pos_of_mul_pos_left (by omega : 0<2^j*k)
  have eq : e=1+2^j*k := by omega
  have form : n=1+2^j*(1+2^j*t) := by rw [← aux,ac]
  have bound : 64*n ≤ (2^j)^4*e^2 := le.trans (by gcongr;exact rough e ee ec en)
  apply impossible (n:=n) (P:=(2:ℤ)^j) (k:=k) (e:=e) (r:=r) (s:=s)
    (t:=t) (m:=m) (θ:=θ) (z:=z)
  · exact_mod_cast pp
  · exact_mod_cast kp
  · exact_mod_cast rp
  · exact_mod_cast ord
  · exact_mod_cast eq
  · exact_mod_cast prod
  · exact_mod_cast form
  · exact_mod_cast bound
  · exact_mod_cast le'
  · exact_mod_cast th
  · exact_mod_cast lo
  · exact_mod_cast hi
  · exact_mod_cast digits
end BitRace.Fold
