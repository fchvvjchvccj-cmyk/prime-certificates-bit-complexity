import tools.e3.FoldEnd
namespace BitRace.Fold

theorem ratio (d u v : ℤ) :
    4*u*v*((1+u*d)*(1+v*d))+(u-v)^2=(2*u*v*d+u+v)^2 := by ring

theorem short {H K a b : ℕ} (hp : 1<H) (ap : 1≤a) (bp : 1≤b)
    (eq : K=H*(a*b)+a+b) (lt : K<H*(H-1)) :
    K%H=a+b ∧ K/H=a*b := by
  have sum : a+b<H := by
    by_contra! h
    have u : 0 ≤ ((a:ℤ)-1)*(b-1) := mul_nonneg (by omega) (by omega)
    have g : H-1 ≤ a*b := by
      have u' : (a:ℤ)+b≤a*b+1 := by linarith
      omega
    have := Nat.mul_le_mul_left H g
    omega
  rw [show K=a+b+H*(a*b) by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sum,
    Nat.add_mul_div_left _ _ (by omega : 0<H),Nat.div_eq_of_lt sum,zero_add]
  exact ⟨rfl,rfl⟩

theorem finishMix {n p : ℕ} (pr : p.Prime) (pp : 8≤p)
    (shape : n+18*p=24*p^2+1) (w : ZMod n) (top : w^p=1) (diff : w≠1) : n.Prime := by
  have big : 1<n := by nlinarith
  have eq : n-1=2*p*(12*p-9) := by
    rw [Nat.mul_sub,show 2*p*(12*p)=24*p^2 by ring,show 2*p*9=18*p by ring];omega
  have dn : 2*p ∣ n-1 := ⟨_,eq⟩
  have co : p.Coprime n := by
    apply pr.coprime_iff_not_dvd.mpr
    intro g
    have y := Nat.dvd_sub g ((dvd_mul_left p 2).trans dn)
    rw [show n-(n-1)=1 by omega] at y
    exact pr.not_dvd_one y
  obtain ⟨q,pq,dv,ne⟩ := visible big pr.pos co top diff
  let : Fact q.Prime := ⟨pq⟩
  let x := ZMod.castHom dv (ZMod q) w
  have y : x^p=1 := by unfold x;rw [← map_pow,top,map_one]
  have nz : x≠0 := by intro t;rw [t,zero_pow pr.ne_zero] at y;exact zero_ne_one y
  have op : orderOf x=p := by
    rcases pr.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one y) with a|a
    · have g := pow_orderOf_eq_one x
      rw [a,pow_one] at g
      exact (ne g).elim
    exact a
  have oq : Odd q := by
    have : Odd n := by rw [Nat.odd_iff];omega
    exact Nat.not_even_iff_odd.mp fun h => Nat.not_even_iff_odd.mpr this
      (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp h).trans dv))
  have cp := Nat.coprime_two_left.mpr (pr.odd_of_ne_two (by omega))
  have dq : 2*p ∣ q-1 := cp.mul_dvd_of_dvd_of_dvd (by rw [Nat.odd_iff] at oq;omega)
    (op ▸ ZMod.orderOf_dvd_card_sub_one nz)
  by_contra bad
  obtain ⟨a,b,ap,ab,fac⟩ := product big pq dv bad dq dn
  have e : 12*p=2*p*(a*b)+a+b+9 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<2*p by positivity)
    nlinarith only [shape,fac]
  have low : a*b < 6 := by
    by_contra! h
    have h' := Nat.mul_le_mul_left (2*p) h
    nlinarith
  have sum : a+b ≤ a*b+1 := by
    have u : 0 ≤ ((a:ℤ)-1)*(b-1) := mul_nonneg (by omega) (by omega)
    have u' : (a:ℤ)+b≤a*b+1 := by linarith
    exact_mod_cast u'
  have h' := Nat.mul_le_mul_left (2*p) (show a*b≤5 by omega)
  nlinarith
end BitRace.Fold
