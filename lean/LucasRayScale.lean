import LucasRayPrime

/-! 乘回分母的整数因式分解和无需信任生成端的单字段存在定理。 -/
namespace LucasRay
open BitRace.Hidden LucasSmooth
variable {R : Type} [CommRing R] {n i j : ℕ}

def N (x : R × R) := x.1^2-x.1*x.2+x.2^2
def tr (x : R × R) := 2*x.1^2-2*x.1*x.2-x.2^2

theorem norms (a c : R) (k : ℕ) : N (pair a c k)=(a^2-a*c+c^2)^k := by
  induction k with
  | zero => simp [N,pair]
  | succ k ih =>
    rw [pow_succ,←ih]
    simp only [N,pair]
    ring

theorem scaled (a c t : R) (link : (a^2-a*c+c^2)*t=2*a^2-2*a*c-c^2) (k : ℕ) :
    (a^2-a*c+c^2)^k*D t k=tr (pair a c k) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [D,tr,pair]
  | one => simpa [D,tr,pair] using link
  | more k x y =>
    rw [D,pow_succ,mul_sub,show
      (a^2-a*c+c^2)^(k+1)*(a^2-a*c+c^2)*(t*D t (k+1))=
      ((a^2-a*c+c^2)*t)*((a^2-a*c+c^2)^(k+1)*D t (k+1)) by ring,
      y,link,show (a^2-a*c+c^2)^(k+1)*(a^2-a*c+c^2)*D t k=
      (a^2-a*c+c^2)^2*((a^2-a*c+c^2)^k*D t k) by ring,x]
    simp only [pair,tr]
    ring

theorem factor (a c t : R) (m : a^2-a*c+c^2=13) (z : 2*a^2-2*a*c-c^2= -1)
    (h : 13*t= -1) (k : ℕ) :
    let x := pair a c k
    13^k*(D t k-1)=(x.1+x.2)*(x.1-2*x.2) := by
  have f := scaled a c t (by rw [m,z,h]) k
  have g := norms a c k
  rw [m] at f g
  rw [mul_sub,f,mul_one,←g]
  simp only [N,tr]
  ring

theorem mapPair {S : Type} [CommRing S] (f : R →+* S) (a c : R) (t : ℕ) :
    pair (f a) (f c) t=(f (pair a c t).1,f (pair a c t).2) := by
  induction t with
  | zero => simp [pair]
  | succ t ih => simp only [pair,ih,map_mul,map_add,map_sub]

theorem provide (hn : n.Prime) (hn6 : 6 ∣ n+1) (hi : 0 < i) (hj : 0<j)
    (a c : ZMod n) (hc : c=3 ∨ c= -3) (ok : test a c (j*i)=0) :
    (pair a c j).2≠0 ∧ ∃ y : ZMod n, y*(pair a c j).2=(pair a c j).1 ∧ test y 1 i=0 := by
  let : Fact n.Prime := ⟨hn⟩
  let K := AlgebraicClosure (ZMod n)
  let f := algebraMap (ZMod n) K
  have two : (2:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=2),Ne,CharP.cast_eq_zero_iff K n]
    intro h
    have e : n=2 := (Nat.prime_dvd_prime_iff_eq hn (by decide)).mp h
    omega
  have three : (3:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=3),Ne,CharP.cast_eq_zero_iff K n]
    intro h
    have e : n=3 := (Nat.prime_dvd_prime_iff_eq hn (by decide)).mp h
    omega
  obtain ⟨w,v,uv,s⟩ := LucasBraid.roots two (-1:K)
  have t := supply w v uv s.symm three (f a) (f c)
    (by rcases hc with e|e <;> simp [e,map_ofNat,three]) hi hj
    (by rw [←maptest,ok,map_zero])
  rw [mapPair] at t
  have h : (pair a c j).2≠0 := fun e => t.1 (by simp [e])
  refine ⟨h, (pair a c j).1/(pair a c j).2,div_mul_cancel₀ _ h,?_⟩
  apply f.injective
  rw [maptest,map_div₀,map_one,map_zero]
  exact t.2

theorem single_iff (si : Support i) (sh : Profile n (i*6))
    (q : n%13=11 ∨ n%13=6) :
    n.Prime ↔ ∃ y : ZMod n, test y 1 i=0 := by
  refine ⟨fun h => ?_,fun ⟨y,h⟩ => single si sh y h⟩
  let j := (i*6)^3+i*6
  have six : n+1=6*(j*i) := by rw [sh.shape];unfold j;ring
  have d : 6 ∣ n+1 := ⟨_,six⟩
  have pos : 0<j := by have h := si.1;unfold j;positivity
  have a := complete h six q
  unfold fixed at a
  split at a
  · obtain ⟨_,y,_,e⟩ := provide h d si.1 pos (-4) (-3) (.inr rfl) (by rwa [leftSeed])
    exact ⟨y,e⟩
  obtain ⟨_,y,_,e⟩ := provide h d si.1 pos (-1) 3 (.inl rfl) (by rwa [rightSeed])
  exact ⟨y,e⟩

theorem unbound : 1680911=19*88469 ∧ ¬Nat.Prime 1680911 ∧
    pair (1:ℤ) (-1) 6=(-27,0) := by
  refine ⟨rfl,?_,by decide +kernel⟩
  intro h
  have v := (Nat.dvd_prime h).mp (show 19 ∣ 1680911 from ⟨88469,rfl⟩)
  omega

end LucasRay
