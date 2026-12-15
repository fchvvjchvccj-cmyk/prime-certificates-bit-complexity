import tools.e3.LiftKCover
import tools.e3.LiftKOffset
import tools.e3.FoldSeven
namespace BitRace.LiftK
set_option maxHeartbeats 1700000

def Clear (n L : ℕ) := ∀ a b : ℕ, 1≤a → 1≤b → n≠(1+L*a)*(1+L*b)
def Large (P t k : ℕ) := 0≤delta P t ∧ ∃ x : ℕ,
  x^64<P^20 ∧ guess P t=k+(x:ℤ)

theorem cover {P n t k r s : ℕ} (pp : 2^192≤P) (kp : 1≤k)
    (rp : 1≤r) (ord : r ≤ s) (size : (2*n)^32≤P^193)
    (form : n=1+P*(1+P*t)) (prod : n=(1+P*(1+P*k)*r)*(1+P*(1+P*k)*s)) :
    k^64<P^23 ∨ Large P t k := by
  by_cases h : k^64<P^23
  · exact .inl h
  obtain ⟨l,lp,b,eq⟩ := unpack pp kp rp ord size form prod
  obtain ⟨ll,rl,kl,kr⟩ := scale pp kp rp lp b (le_of_not_gt h)
  obtain ⟨f,g,_⟩ := exactDigits (P:=P) (k:=k) (r:=r) (l:=l) (by omega) (by omega)
    (by omega) (by omega) (by exact_mod_cast rl) (by exact_mod_cast kl) (by exact_mod_cast kr) eq
  obtain ⟨pos,xp,xl⟩ := root (by omega) (by omega) (by exact_mod_cast rl) f g
  let x := (guess P t-k).toNat
  have lr := le_mul_of_one_le_left (Nat.zero_le l) rp
  have u : x ≤ r*l := by unfold x;omega
  exact .inr ⟨pos,x,(Nat.pow_le_pow_left u 64).trans_lt ll,by unfold x;omega⟩

theorem gate {n C j t : ℕ} (big : 1<n) (cb : 1<C) (pp : 2^192 ≤ 2^j)
    (ac : n=1+2^j*C) (aux : C=1+2^j*t) (size : (2*n)^32≤(2^j)^193)
    (main : (3:ZMod n)^((n-1)/2)= -1) (miss : (3:ZMod n)^C≠3)
    (neg : (3:ZMod C)^((C-1)/2)= -1)
    (small : ∀ k : ℕ, 1≤k → 1+2^j*k ∣ C → k^64<(2^j)^23 →
      Clear n (2^j*(1+2^j*k)))
    (large : ∀ k : ℕ, 1≤k → 1+2^j*k ∣ C → (2^j)^23≤k^64 → Large (2^j) t k →
      Clear n (2^j*(1+2^j*k))) : n.Prime := by
  have ev : Even (2^j : ℕ) := even_iff_two_dvd.mpr
    (dvd_pow_self _ (by intro h;rw [h,pow_zero] at pp;omega))
  have odd : Odd n := by rw [ac,add_comm];exact (ev.mul_right C).add_one
  have oc : Odd C := by rw [aux,add_comm];exact (ev.mul_right t).add_one
  obtain ⟨q,e,pr,dv,ee,ec,en,dq,dn⟩ := Fold.power big cb odd oc ac aux main miss neg
  by_contra bad
  obtain ⟨r,s,rp,ord,prod⟩ := Fold.product big pr dv bad dq dn
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' ee.le).mp en.symm
  have kp : 0<k := Nat.pos_of_mul_pos_left (by omega : 0<2^j*k)
  rw [show e=1+2^j*k by omega] at ec prod
  by_cases h : k^64 < (2^j)^23
  · exact small k kp ec h r s rp (rp.trans ord) prod
  have a := (cover pp kp rp ord size (by rw [← aux,ac]) prod).resolve_left h
  exact large k kp ec (le_of_not_gt h) a r s rp (rp.trans ord) prod
end BitRace.LiftK
