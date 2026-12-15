import LucasQuartEnd
namespace LucasQuart
open BitRace.Hidden LucasBraid LucasTwoGate

theorem oddLift (i m : ℕ) (h : ¬2^(i+1) ∣ m) : ∃ t : ℕ, Odd t ∧ m ∣ 2^i*t := by
  induction i generalizing m with
  | zero =>
    exact ⟨m,by rw [Nat.odd_iff];norm_num at h;omega,by simp⟩
  | succ i ih =>
    by_cases a : 2 ∣ m
    · obtain ⟨l,rfl⟩ := a
      rw [pow_succ',mul_dvd_mul_iff_left (by decide : (2:ℕ)≠0)] at h
      obtain ⟨t,o,w⟩ := ih l h
      exact ⟨t,o,by rw [pow_succ',mul_assoc];exact Nat.mul_dvd_mul_left _ w⟩
    exact ⟨m,by rw [Nat.odd_iff];omega,dvd_mul_left ..⟩

variable {K : Type} [Field K] {x u y v : K} {i p n H : ℕ}

theorem clash (two : (2:K)≠0) (a : x*u=1) (b : y*v=1)
    (e : x+u+(y+v)=0) {t : ℕ} (o : Odd t)
    (r : x^t=1) (s : y^t=1) : False := by
  have w : v^t=1 := by simpa [s] using (show y^t*v^t=1 by rw [←mul_pow,b,one_pow])
  have h : (x+y)*(x+v)=0 := by linear_combination x*e-a+b
  rcases mul_eq_zero.mp h with l|l
  · rw [eq_neg_of_add_eq_zero_left l,o.neg_pow,s] at r
    exact two (by linear_combination -r)
  rw [eq_neg_of_add_eq_zero_left l,o.neg_pow,w] at r
  exact two (by linear_combination -r)

theorem localPair [Fact p.Prime] [CharP K p] (two : (2:K)≠0)
    (a : x*u=1) (b : y*v=1) (s : (x+u)^p=x+u) (t : (y+v)^p=y+v)
    (eq : timesD (x+u) 2 i + timesD (y+v) 2 i=0) :
    2^(i+1) ∣ p-1 ∨ 2^(i+1) ∣ p+1 := by
  by_contra! bad
  obtain ⟨m,o,w⟩ := oddLift i _ bad.1
  obtain ⟨l,r,d⟩ := oddLift i _ bad.2
  have h {g z : K} (a : g*z=1) (b : (g+z)^p=g+z) : (g^(2^i))^(m*l)=1 := by
    rw [←pow_mul]
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact (sign a b).elim (fun h => h.trans (w.trans (by rw [←mul_assoc];exact dvd_mul_right ..)))
        (fun h => h.trans (d.trans (by rw [mul_comm m,←mul_assoc];exact dvd_mul_right ..)))
  rw [evalTimes a,evalTimes b] at eq
  exact clash two (by rw [←mul_pow,a,one_pow]) (by rw [←mul_pow,b,one_pow]) eq (o.mul r) (h a s) (h b t)

theorem close (sh : Shape n H) (pr : p.Prime) (dv : p ∣ n)
    (dir : H ∣ p-1 ∨ H ∣ p+1) : n.Prime := by
  have d : H ∣ n+1 := by rw [sh.shape];exact dvd_add (dvd_pow_self _ (by decide)) (dvd_pow_self _ (by decide))
  have g := sh.big
  have e := sh.shape
  obtain ⟨v,hv⟩ := dv
  by_cases a : v=1
  · rwa [hv,a,mul_one]
  have h : 1<v := by
    by_contra! l
    have f : v=0 := by omega
    rw [f,mul_zero] at hv
    nlinarith [show 0≤(H:ℕ)^4 by positivity]
  obtain ⟨x,hx,_,dx,ex⟩ := BitRace.Hidden.complementary hv pr.one_lt h d dir
  exact (exclude sh hx dx ex).elim

theorem sound (sh : Shape n (2^(i+1))) (X Y : ZMod n)
    (ok : timesD X 2 i+timesD Y 2 i=0) : n.Prime := by
  have h := sh.big
  have e := sh.shape
  have b : 1<n := by nlinarith
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  have nn : 2 ∣ n+1 := by
    rw [e];apply dvd_add <;> apply dvd_pow <;> first | exact dvd_pow_self _ (by omega) | decide
  have nt : p≠2 := by intro q;subst p;omega
  let : Fact p.Prime := ⟨pr⟩
  let E := AlgebraicClosure (ZMod p)
  let g := (algebraMap (ZMod p) E).comp (ZMod.castHom dv (ZMod p))
  have two : (2:E)≠0 := by
    rw [←Nat.cast_ofNat (R:=E) (n:=2),Ne,CharP.cast_eq_zero_iff E p]
    exact fun h => nt ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h)
  obtain ⟨x,u,a,hx⟩ := roots two (g X)
  obtain ⟨y,v,c,hy⟩ := roots two (g Y)
  apply close sh pr dv
  apply localPair (x:=x) (u:=u) (y:=y) (v:=v) two a c
  · rw [←hx];simp [g,←map_pow,ZMod.pow_card]
  · rw [←hy];simp [g,←map_pow,ZMod.pow_card]
  rw [←hx,←hy,←mapTimes,←mapTimes,←map_add,ok,map_zero]

end LucasQuart
