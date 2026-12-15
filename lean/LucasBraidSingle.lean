import LucasBraidReplay

namespace LucasBraid
open LucasTwoGate BitRace.Hidden LucasDelta LucasDeltaFast
variable {p n k : ℕ}

theorem point {K : Type} [Field K] [Fact p.Prime] [CharP K p] {x u : K}
    (a : x*u=1) (f : (x+u)^p=x+u) (i j : ℕ)
    (two : (2:K)≠0) (se : (7:K)≠0)
    (ok : six (front k (x^i+u^i)) (-(front k (x^j+u^j)))=0) :
    rank 1 k ∣ p-1 ∨ rank 1 k ∣ p+1 := by
  have unit (b : ℕ) : x^b*u^b=1 := by rw [←mul_pow,a,one_pow]
  have h := (dual (unit i) (unit j) ok).1
  rcases mul_eq_zero.mp h with s|s
  · have z : x^i*x^j*(u^i*u^j)=1 := by rw [mul_mul_mul_comm,unit,unit,one_mul]
    rw [←(exactGate two se z 1 k).mp s]
    apply sign z
    rw [add_pow_char,mul_pow,mul_pow]
    rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,mul_comm i p,mul_comm j p,pow_mul,pow_mul,pow_mul,pow_mul]
    rcases flip a f with ⟨h,r⟩|⟨h,r⟩ <;> rw [h,r]
    ring
  have z : x^i*u^j*(u^i*x^j)=1 := by rw [mul_mul_mul_comm,unit,mul_comm (u^j),unit,one_mul]
  rw [←(exactGate two se z 1 k).mp s]
  apply sign z
  rw [add_pow_char,mul_pow,mul_pow]
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,mul_comm i p,mul_comm j p,pow_mul,pow_mul,pow_mul,pow_mul]
  rcases flip a f with ⟨h,r⟩|⟨h,r⟩ <;> rw [h,r]
  ring

theorem single (gt : 1<n) (div : width k ∣ n+1) (cut : Exclude n k)
    (X : ZMod n) (c a r : ℕ)
    (ok : gate k (D X c) (D (timesD X 7 r) a)=0) : n.Prime := by
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  have cp : n.Coprime (width k) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).of_dvd_right div
  have no := (Nat.Prime.coprime_iff_not_dvd pr).mp (cp.of_dvd_left dv)
  have nt : p≠2 := by intro e;apply no;rw [e];exact dvd_mul_of_dvd_left (by decide) _
  have ns : p≠7 := by intro e;apply no;rw [e];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  let : Fact p.Prime := ⟨pr⟩
  let E := AlgebraicClosure (ZMod p)
  let g := (algebraMap (ZMod p) E).comp (ZMod.castHom dv (ZMod p))
  have two : (2:E)≠0 := by
    rw [←Nat.cast_ofNat (R:=E) (n:=2),Ne,CharP.cast_eq_zero_iff E p]
    exact fun h => nt ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h)
  have se : (7:E)≠0 := by
    rw [←Nat.cast_ofNat (R:=E) (n:=7),Ne,CharP.cast_eq_zero_iff E p]
    exact fun h => ns ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h)
  obtain ⟨x,u,h,hx⟩ := roots two (g X)
  have f : (x+u)^p=x+u := by rw [←hx];simp [g,←map_pow,ZMod.pow_card]
  have b : x^(7^r)*u^(7^r)=1 := by rw [←mul_pow,h,one_pow]
  have q := congrArg g ok
  unfold gate six at q
  simp only [map_add,map_sub,map_zero,map_mul,map_pow,map_ofNat,map_neg,mapFront,mapD,mapTimes,hx,
    evalTimes h,traceD h,traceD b,←pow_mul] at q
  have sg := point (k:=k) h f c (7^r*a) two se q
  have dir := sg.imp (fun u => (smaller k).trans u) (fun u => (smaller k).trans u)
  by_contra bad
  obtain ⟨v,hv⟩ := dv
  have hv' : 1<v := by
    by_contra! r
    interval_cases v
    · simp at hv;omega
    · simp at hv;exact bad (hv.symm ▸ pr)
  obtain ⟨y,hy,_,dy,ey⟩ := complementary hv pr.one_lt hv' div dir
  exact cut y hy dy ey
end LucasBraid
