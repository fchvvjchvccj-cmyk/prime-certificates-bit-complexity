import RaceHexCycle

/-! 周期闭环、特征指数和一字质量。解析估计由外部定理给出。 -/
namespace BitRace.Hex
variable {K : Type} [Field K] {t x : K}

theorem cycle (h : sextic t x=0) (three : (3:K)≠0) :
    gam^[6] x=x := by
  have q : (2-x)*gam^[5] x=x+1 := sub_eq_zero.mp (sixRoots h three 5)
  have u := safe (stays h three 5) three
  rw [show 6=5+1 by decide,Function.iterate_succ_apply']
  change (2*gam^[5] x-1)/(gam^[5] x+1)=x
  rw [div_eq_iff u];linear_combination q

theorem distinct (h : sextic t x=0) (two : (2:K)≠0) (three : (3:K)≠0)
    (reg : t^2-t+1≠0) (i j : Fin 6) (z : i.val<j.val) :
    gam^[i.val] x≠gam^[j.val] x := by
  intro e
  have u := congrArg (gam^[6-i.val]) e
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply,
    Nat.sub_add_cancel (by omega),cycle h three,
    show 6-i.val+j.val=j.val-i.val+6 by omega,Function.iterate_add_apply,cycle h three] at u
  exact free h two three reg ⟨j.val-i.val,by omega⟩ (by
    intro f;have := congrArg Fin.val f;simp at this;omega) u.symm

theorem positive {a z : K} {e : ℕ} (h : a≠0) (eq : a^(6*e+1)=z*a) :
    (a^6)^e=z := by
  rw [pow_succ,pow_mul] at eq
  exact mul_right_cancel₀ h eq

theorem negative {a z : K} {p e : ℕ} (eq : a^p*a=z⁻¹) (r : p+1=6*e) :
    (a^6)^e=z⁻¹ := by rw [←pow_mul,←r,pow_succ,eq]

theorem bitCount {b k : ℕ} (big : 524289≤b) (omegaBound : 16*k≤16*32768+6*b) :
    (20000*2^k)^2≤2^(b-1) := by
  apply le_trans (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (by decide : 20000≤2^15)) 2)
  rw [←pow_add,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem mass {p b g e : ℕ} (large : 100000<p) (bits : 2^(b-1)≤p) (pos : 0<b)
    (tiny : 1000*e≤p) (lower : (p-1)*294≤3*484*g+484*e) :
    2^b<10*g := by
  have t := fraction large tiny g lower
  rw [show 2^b=2^(b-1)*2 by rw [←pow_succ,Nat.sub_add_cancel pos]]
  omega

end BitRace.Hex
