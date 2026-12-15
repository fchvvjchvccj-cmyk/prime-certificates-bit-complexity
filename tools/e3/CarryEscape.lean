import tools.e3.CarryGate

/-! 在两个指数均为奇数的分支上构造真正漏筛的实例。
    三次选择参数分别固定轮筛、两个互素因子及短字空间。 -/
namespace BitRace.Replay.Composite.CarryTrap.Escape

open LiveReuse BitRace.ShortOrder.Prefix.Shift
variable {u s t M W d : ℕ}

def f (u : ℕ) := (2^u)^3 + 2*2^u + 1

theorem shape (h : 2 ≤ u) : f u = form (u+1) (2*u-1) := by
  rw [form,mul_add,mul_one,← pow_add,show u+1+(2*u-1)=u*3 by omega,
    pow_mul,pow_succ' _ u,f]

theorem size (h : 2 ≤ u) : (f u).size = 3*u+1 := by
  have hi := Nat.pow_lt_pow_right (by decide : 1 < 2) (show u+2 < 3*u by omega)
  rw [pow_add] at hi
  have p := Nat.two_pow_pos u
  rw [f,← pow_mul,mul_comm u 3]
  have lo := Nat.lt_size.mpr (show 2^(3*u) ≤ 2^(3*u)+2*2^u+1 by omega)
  have up := Nat.size_le.mpr (show 2^(3*u)+2*2^u+1 < 2^(3*u+1) by rw [pow_succ];omega)
  omega

theorem odd (h : 2 ≤ u) : Odd (f u) := by
  rw [shape h,form]
  exact ((even_two.pow_of_ne_zero (Nat.succ_ne_zero _)).mul_right _).add_one

private theorem misses {x y : ℕ} (h : Odd y) : test x y = false := by
  have he := h.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x y))
  exact decide_eq_false (by rw [Nat.odd_iff] at he;omega : ¬ 2 ∣ y / x.gcd y)

theorem bypass (h : 2 ≤ u) (he : Even u) : gate (u+1) (2*u-1) = false := by
  have a : Odd (2*u-1) := Nat.odd_iff.mpr (by omega)
  simp [gate,misses a,misses he.add_one]

theorem period (hw : Odd W) (h : u = t + W.totient*s) :
    f u ≡ f t [MOD W] := by
  have hp : (2:ℕ)^u ≡ 2^t [MOD W] := by
    rw [h,pow_add,pow_mul]
    simpa using ((Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hw)).pow s).mul_left (2^t)
  exact ((hp.pow 3).add (hp.mul_left 2)).add_right 1

theorem extend (hw : Odd W) (ht : Even t) (b : ℕ) :
    ∃ u, t+b < u ∧ Even u ∧ f u ≡ f t [MOD W] := by
  refine ⟨t+W.totient*(2*(b+1)),?_,ht.add ((even_two.mul_right _).mul_left _),period hw rfl⟩
  have := Nat.le_mul_of_pos_left (2*(b+1)) (Nat.totient_pos.mpr hw.pos)
  omega

theorem seed (hw : Odd W) :
    ∃ s a e, 2 ≤ s ∧ Even s ∧ (f s).Coprime W ∧
      f s = a*e ∧ 1 < a ∧ 8190 < e ∧ a.Coprime e := by
  let t := W.totient*2
  have ht : 2 ≤ t := by have := Nat.totient_pos.mpr hw.pos;unfold t;omega
  have ev : Even t := even_two.mul_left _
  have hr : f t ≡ 4 [MOD W] := period (s := 2) (t := 0) hw (by simp [t])
  let a := f t
  have ha : 1 < a := Nat.lt_size.mp (by rw [size ht];omega : 1 < (f t).size)
  obtain ⟨s,hs,es,r⟩ := extend (hw.mul ((odd ht).mul (odd ht))) ev 10
  have h₁ := (r.of_dvd (dvd_mul_right _ _)).trans hr
  have h₂ : f s ≡ a [MOD a*a] := r.of_dvd (dvd_mul_left _ _)
  have dv : a ∣ f s := (Nat.modEq_zero_iff_dvd.mp
    ((h₂.of_dvd (dvd_mul_right _ _)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl a))))
  obtain ⟨e,eq⟩ := dv
  have eu : e ≡ 1 [MOD a] := by
    rw [eq] at h₂
    have h₃ : a*e ≡ a*1 [MOD a*a] := by simpa using h₂
    rw [Nat.ModEq,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at h₃
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) h₃
  have high : 2^13*a < f s := by
    have ub : a < 2^(3*t+1) := by simpa [a,size ht] using Nat.lt_size_self (f t)
    have m := Nat.mul_lt_mul_of_pos_left ub (Nat.two_pow_pos 13)
    rw [← pow_add] at m
    exact m.trans_le (Nat.lt_size.mp (by rw [size (by omega)];omega))
  rw [eq,mul_comm] at high
  have := Nat.lt_of_mul_lt_mul_left high
  refine ⟨s,a,e,by omega,es,h₁.gcd_eq.trans ?_,eq,ha,by omega,?_⟩
  · exact (Nat.coprime_two_left.mpr hw).pow_left 2
  · exact Nat.Coprime.symm (eu.gcd_eq.trans (Nat.coprime_one_left _))

theorem window (hu : 131072 ≤ u) (hd : d = loss (f u).size) :
    8*d ≤ u ∧ 3*d+2 ≤ u+1 ∧ 2*(u+1) ≤ (2*u-1)+3*d ∧
    2*(2*u-1)+7*d+2 ≤ 5*(u+1) ∧ 2*u-1 ≠ 2*(u+1)+2 := by
  have aux (j : ℕ) (h : 16 ≤ j) : 24*(43+13*(j+1))+1 ≤ 2^j := by
    induction j, h using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ];omega
  rw [size (by omega),loss] at hd
  have hs : 17 < (3*u+1).size := Nat.lt_size.mpr (by omega)
  have ht := Nat.lt_size.mp (show (3*u+1).size-1 < (3*u+1).size by omega)
  have := aux ((3*u+1).size-1) (by omega)
  omega

def exponent (u d : ℕ) := (2^(2*u-1)+1)*2^(u-d)

theorem runs_out {z : Bits} (hu : 131072 ≤ u) (hd : d = loss (f u).size)
    (bad : Bad M (f u) z) :
    let x := (value (f u) z : ZMod (f u))^exponent u d
    rise x (d+1) = none ∧ squares x (d+1) = d := by
  intro x
  apply full
  have hb := (window hu hd).1
  have hn := Nat.lt_size.mp (show 1 < (f u).size by rw [size (by omega)];omega)
  intro hit
  apply bad.fail
  unfold x exponent at hit
  rw [← pow_mul,mul_assoc,← pow_add,show u-d+(d+1) = u+1 by omega,mul_comm,
    show 2^(u+1)*(2^(2*u-1)+1) = f u-1 by rw [shape (by omega),form,Nat.add_sub_cancel],
    ← Nat.cast_pow,← Nat.cast_one (R := ZMod (f u)),ZMod.natCast_eq_natCast_iff] at hit
  exact Eq.trans hit (Nat.mod_eq_of_lt hn)

/-- 只要求存在放行字。使用一个非单位余类迫使总幂失败，不主张能过额外的互素检查。 -/
theorem family (hm : 131072 ≤ M) (hw : Odd W) (b : ℕ) :
    ∃ u z, M ≤ u ∧ b < (f u).size ∧ (f u).Coprime W ∧ ¬ (f u).Prime ∧
      gate (u+1) (2*u-1) = false ∧ Bad M (f u) z ∧
      let d := loss (f u).size
      let x := (value (f u) z : ZMod (f u))^exponent u d
      rise x (d+1) = none ∧ squares x (d+1) = d := by
  obtain ⟨s,a,e,hs,es,cp,eq,ha,he,ae⟩ := seed hw
  obtain ⟨u,hu,ev,r⟩ := extend (hw.mul (odd hs)) es (M+b+3*s+1)
  have big : M ≤ u := by omega
  have hb := size (by omega : 2 ≤ u)
  have cop : (f u).Coprime W := (r.of_dvd (dvd_mul_right _ _)).gcd_eq.trans cp
  have dv : a*e ∣ f u := by
    rw [← eq]
    exact Nat.modEq_zero_iff_dvd.mp ((r.of_dvd (dvd_mul_left _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have small : a*e ≤ 2^(WordScan.width (f u).size) := by
    rw [← eq]
    apply le_of_lt
    apply Nat.size_le.mp
    rw [size hs,hb];unfold WordScan.width;omega
  obtain ⟨z,bad⟩ := reach hm (by omega : M ≤ (f u).size) (odd (by omega))
    ((dvd_mul_right _ _).trans dv) ((dvd_mul_left _ _).trans dv) ha he ae small
  exact ⟨u,z,big,by omega,cop,composite bad,bypass (by omega) ev,bad,
    runs_out (by omega) rfl bad⟩

end BitRace.Replay.Composite.CarryTrap.Escape
