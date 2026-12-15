import LucasRay

/-! 单字段和固定整数递推的两个独立可靠性证明。只需最小素因子。 -/
namespace LucasRay
open LucasSmooth
variable {i j n p : ℕ}

theorem localDir (si : Support i) (pos : 0 < j) (d : i*6 ∣ n+1)
    (pr : p.Prime) (dv : p ∣ n) (a c : ZMod n)
    (hc : c=1 ∨ c=3 ∨ c= -3) (ok : test a c (j*i)=0) :
    i*6 ∣ p-1 ∨ i*6 ∣ p+1 := by
  let : Fact p.Prime := ⟨pr⟩
  let E := AlgebraicClosure (ZMod p)
  let g := (algebraMap (ZMod p) E).comp (ZMod.castHom dv (ZMod p))
  have cp : n.Coprime (i*6) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).of_dvd_right d
  have no := (Nat.Prime.coprime_iff_not_dvd pr).mp (cp.of_dvd_left dv)
  have two : (2:E)≠0 := by
    rw [←Nat.cast_ofNat (R:=E) (n:=2),Ne,CharP.cast_eq_zero_iff E p]
    intro h
    apply no;rw [(Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h]
    exact dvd_mul_of_dvd_right (by decide : 2 ∣ 6) _
  have three : (3:E)≠0 := by
    rw [←Nat.cast_ofNat (R:=E) (n:=3),Ne,CharP.cast_eq_zero_iff E p]
    intro h
    apply no;rw [(Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h]
    exact dvd_mul_of_dvd_right (by decide : 3 ∣ 6) _
  obtain ⟨w,v,uv,s⟩ := LucasBraid.roots two (-1:E)
  have stable (u : ZMod n) : g u ^ p=g u := by simp [g,←map_pow,ZMod.pow_card]
  have non : g c≠0 := by rcases hc with h|h|h <;> simp [h,map_ofNat,three]
  have e := congrArg g ok
  rw [maptest,map_zero] at e
  exact direction w v uv s.symm two three (stable a) (stable c) non si pos e

theorem single (si : Support i) (sh : Profile n (i*6)) (y : ZMod n)
    (ok : test y 1 i=0) : n.Prime := by
  have d : i*6 ∣ n+1 := by
    rw [sh.shape];exact dvd_add (dvd_pow_self _ (by decide)) (dvd_pow_self _ (by decide))
  have h : n≠1 := by have a := sh.big;have b := sh.shape;nlinarith
  exact close sh (Nat.minFac_prime h) (Nat.minFac_dvd n)
    (localDir si (j:=1) (by decide) d (Nat.minFac_prime h) (Nat.minFac_dvd n)
      y 1 (.inl rfl) (by simpa using ok))

theorem shortClose {Z : ℕ} (big : 3≤Z) (sh : n+1=Z^2+Z)
    (dir : Z ∣ n.minFac-1 ∨ Z ∣ n.minFac+1) : n.Prime := by
  by_contra h
  have gt : 1<n := by nlinarith
  have f := (Nat.minFac_prime (by omega : n≠1)).one_lt
  have b : n.minFac≤Z := by nlinarith [Nat.minFac_sq_le_self (by omega : 0<n) h]
  rcases dir with u|⟨k,hk⟩
  · have a := Nat.le_of_dvd (by omega : 0<n.minFac-1) u
    omega
  have e : k=1 := by
    rcases k with _|_|k
    · simp at hk
    · rfl
    · nlinarith
  rw [e,mul_one] at hk
  have m : n=n.minFac*(n.minFac+3)+1 := by rw [←hk] at sh;nlinarith
  have t := (Nat.dvd_add_iff_right (dvd_mul_right n.minFac (n.minFac+3))).mpr
    (m ▸ Nat.minFac_dvd n : n.minFac ∣ n.minFac*(n.minFac+3)+1)
  exact (by omega : n.minFac≠1) (Nat.eq_one_of_dvd_one t)

def fixed (n k : ℕ) : ZMod n := seq (-5) 13 (if n%13=11 then -7 else 2) k

theorem leftSeed {R : Type} [CommRing R] : test (-4:R) (-3)=seq (-5) 13 (-7) := by
  unfold test
  congr 1 <;> ring

theorem rightSeed {R : Type} [CommRing R] : test (-1:R) 3=seq (-5) 13 2 := by
  unfold test
  congr 1 <;> ring

theorem direct (si : Support i) (sh : n+1=(i*6)^2+i*6)
    (ok : fixed n ((i*6+1)*i)=0) : n.Prime := by
  have big : 3 ≤ i*6 := by have a := si.1;omega
  have d : i*6 ∣ n+1 := by rw [sh];exact dvd_add (dvd_pow_self _ (by decide)) (dvd_refl _)
  have pr := Nat.minFac_prime (by nlinarith : n≠1)
  apply shortClose big sh
  unfold fixed at ok
  split at ok
  · apply localDir si (Nat.succ_pos (i*6)) d pr (Nat.minFac_dvd n) (-4) (-3) (.inr (.inr rfl))
    rwa [leftSeed]
  apply localDir si (Nat.succ_pos (i*6)) d pr (Nat.minFac_dvd n) (-1) 3 (.inr (.inl rfl))
  rwa [rightSeed]

end LucasRay
