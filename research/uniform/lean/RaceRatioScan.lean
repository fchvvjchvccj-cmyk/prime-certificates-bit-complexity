import RaceRatio

/-! 逐次剥去低位。无长零串也可在常数次仿射运算中复核每一项。 -/
namespace BitRace.Ratio
variable {C d u v w j k p q : ℕ}

theorem clip (du : 1≤u) (dv : 1≤v) (dd : 1≤d) (pos : 0<w) (bj : 1≤j)
    (big : 1<j*w^2) (eq : C=(1+u*d)*(1+v*j*w^2*d)) :
    Nat.sqrt (C/(u*v*j)) / w=d := by
  obtain ⟨lo,hi⟩ := BitRace.Recover.scan du dv dd pos big eq bj
  have a : 0<u*v*j := by positivity
  have l := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le a).mpr
    (show (w*d)*(w*d)*(u*v*j)≤C by rwa [←sq,mul_comm]))
  have h := Nat.sqrt_lt.mpr ((Nat.div_lt_iff_lt_mul a).mpr
    (show C<(w*(d+1))*(w*(d+1))*(u*v*j) by rwa [←sq,mul_comm]))
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr
    (by rw [mul_comm _ w];exact h))) ((Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm d w];exact l))

theorem floorStep (R k : ℕ) : R/2^(k+1)=R/2^k/2 := by rw [pow_succ,Nat.div_div_eq_div_mul]

-- (d,L,S) 中 L=w²d，S=w²d²，w=2^k。固定奇偶分支，系数不依赖输入。
def state (w d : ℕ) := (d,w^2,w^2*d,w^2*d^2)

theorem evenStep (w d : ℕ) :
    state (2*w) d=(d,4*w^2,2*(w^2*(2*d)),w^2*(2*d)^2) := by
  unfold state
  simp only [Prod.mk.injEq]
  exact ⟨trivial,by ring,by ring,by ring⟩

theorem oddStep (w d : ℕ) :
    state (2*w) d=(d,4*w^2,2*(w^2*(2*d+1)-w^2),
        w^2*(2*d+1)^2+w^2-2*(w^2*(2*d+1))) := by
  have a : w^2*(2*d+1)-w^2=w^2*(2*d) := by rw [mul_add,mul_one,Nat.add_sub_cancel]
  have b : w^2*(2*d+1)^2+w^2-2*(w^2*(2*d+1))=(2*w)^2*d^2 := by
    rw [Nat.sub_eq_of_eq_add (show w^2*(2*d+1)^2+w^2=(2*w)^2*d^2+2*(w^2*(2*d+1)) by ring)]
  rw [a,b]
  unfold state
  simp only [Prod.mk.injEq]
  exact ⟨trivial,by ring,by ring,trivial⟩

theorem value (w d u v j : ℕ) :
    (1+u*d)*(1+v*j*w^2*d)=1+u*d+v*j*(w^2*d)+u*v*j*(w^2*d^2) := by ring

theorem closest {l r : ℕ} (pr : q.Prime)
    (eq : p*q=l*r) (lr : l≤r) (lp : 0<l) : q≤r := by
  have a : q ∣ l*r := by rw [←eq]; exact dvd_mul_left _ _
  rcases pr.dvd_mul.mp a with h|h
  · exact (Nat.le_of_dvd lp h).trans lr
  · exact Nat.le_of_dvd (lp.trans_le lr) h

theorem scaled {x n : ℕ} (hx : x%8=0) (hy : x%63=61)
    (eq : n=2*(1+x)*(1+3*x)+1) :
    n=6*x^2+8*x+3 ∧ n%504=11 ∧ 3*n-1=2*((1+3*x)+1)^2 ∧
    2*(1+3*x)^2<3*n ∧ 3*((1+x)*(1+3*x))+1=(3*x+2)^2 := by
  rw [eq]
  refine ⟨by ring,?_,?_,by nlinarith,by ring⟩
  · have h : x%504=376 := by omega
    have a : x ≡ 376 [MOD 504] := h
    exact (Nat.ModEq.refl (n:=504) 2 |>.mul (a.add_left 1) |>.mul
      ((a.mul_left 3).add_left 1) |>.add_right 1)
  · apply Nat.sub_eq_of_eq_add
    ring

theorem impossible {r a t : ℕ} (pr : r.Prime) (ne : r≠2)
    (split : r-1=2^a*(2*t+1)) (dv : 2^a ∣ C)
    (x : ZMod r) : x^C ≠ -1 := by
  intro h
  let : Fact r.Prime := ⟨pr⟩
  have nn : (-1:ZMod r)≠1 := by
    intro eq
    have g : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by push_cast;linear_combination -eq)
    exact ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp g)
  have pos : 0<C := Nat.pos_of_ne_zero (by intro u;rw [u,pow_zero] at h;exact nn h.symm)
  have nz : x≠0 := by intro u;rw [u,zero_pow pos.ne'] at h;exact neg_ne_zero.mpr one_ne_zero h.symm
  have eq : (x^C)^(2*t+1)=1 := by
    rw [←pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp ((ZMod.orderOf_dvd_card_sub_one nz).trans
      (by rw [split];exact mul_dvd_mul dv (dvd_refl _)))
  have oo : Odd (2*t+1) := ⟨t,rfl⟩
  exact nn (by rw [h,oo.neg_pow,one_pow] at eq;exact eq)
end BitRace.Ratio
