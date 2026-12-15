import LucasNormTwo
/-! 真实模环入口，只检范数和一个基环多项式。 -/
namespace LucasTwoGate
open LucasNormTwo BitRace.Hidden BitRace.Coupled BitRace.OrbitEnd.Joint.SumGate
variable {p n s k L : ℕ}
def P {R : Type*} [CommRing R] (x : R) := x*(x^2-x-2)+1
def rank (s k : ℕ) := 2^(s+3)*7^(k+1)
def timesD {R : Type*} [CommRing R] (x : R) (d : ℕ) : ℕ → R
  | 0 => x
  | i+1 => D (timesD x d i) d

theorem mapTimes {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (x : R) (d k : ℕ) : g (timesD x d k)=timesD (g x) d k := by
  induction k with
  | zero => rfl
  | succ j ih => rw [timesD,(mapTrace g _ _).1,ih,timesD]

theorem evalTimes {K : Type} [Field K] {x y : K} (unit : x*y=1) (d k : ℕ) :
    timesD (x+y) d k=x^(d^k)+y^(d^k) := by
  induction k with
  | zero => simp [timesD]
  | succ j ih =>
    have e : x^(d^j)*y^(d^j)=1 := by rw [←mul_pow,unit,one_pow]
    rw [timesD,ih,traceD e,pow_succ,pow_mul,pow_mul]

def test (s k : ℕ) (U : ZMod n) := P (timesD (timesD (-2*U^2-2) 2 (s+2)) 7 k)

theorem exactGate {K : Type} [Field K] {x y : K} (two : (2:K)≠0) (se : (7:K)≠0)
    (unit : x*y=1) (s k : ℕ) :
    P (timesD (timesD (x+y) 2 (s+2)) 7 k)=0 ↔ orderOf x=rank s k := by
  let t := 2^(s+2)*7^k
  have inv : x^t*y^t=1 := by rw [←mul_pow,unit,one_pow]
  have e : x^(2^(s+2))*y^(2^(s+2))=1 := by rw [←mul_pow,unit,one_pow]
  rw [evalTimes unit,evalTimes e,←pow_mul,←pow_mul,show ∀ a : K, P a= -cubic (-a) from fun a => by unfold P cubic;ring,neg_eq_zero]
  rw [fourteen two se inv,restore (by unfold t;positivity) _]
  · unfold rank t
    rw [show s+3=s+2+1 by omega,pow_succ (2:ℕ) (s+2),pow_succ (7:ℕ) k]
    ring_nf
  intro q h d
  rcases h.dvd_mul.mp d with a|a
  · exact (h.dvd_of_dvd_pow a).trans (by decide : 2 ∣ 14)
  · exact (h.dvd_of_dvd_pow a).trans (by decide : 7 ∣ 14)

theorem factor (hp : p.Prime) (gt : 3<p) (ne : p≠7) (dv : p ∣ n)
    (con : n ≡ 1 [MOD 3]) (shape : ∃ j, n+1=rank s k*(2*j+1))
    (U V : ZMod n) (norm : U^2-3*V^2= -2) (ok : test s k U=0) :
    p ≡ 1 [MOD 6*rank s k] ∨ p ≡ n [MOD 6*rank s k] := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let g := (algebraMap (ZMod p) K).comp (ZMod.castHom dv (ZMod p))
  have two : (2:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=2),Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p)
  have th : (3:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=3),Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) gt
  have se : (7:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=7),Ne,CharP.cast_eq_zero_iff K p]
    exact fun h => ne (((Nat.dvd_prime (by decide : Nat.Prime 7)).mp h).resolve_left hp.ne_one)
  have nm := congrArg g norm
  simp only [map_sub,map_pow,map_mul,map_ofNat,map_neg] at nm
  obtain ⟨d,sq⟩ := IsAlgClosed.exists_pow_nat_eq (3:K) (by decide : 0<2)
  have tr := trace two sq nm
  have t := congrArg g ok
  unfold test P at t
  simp only [map_add,map_one,map_sub,map_mul,map_pow,map_ofNat,map_zero] at t
  rw [mapTimes,mapTimes,map_sub,map_mul,map_neg,map_ofNat,map_pow,←tr.2.2] at t
  have o := (exactGate two se tr.2.1 s k).mp t
  have fu (a : ZMod n) : g a^p=g a := by simp [g,← map_pow,ZMod.pow_card]
  have cp : Nat.Coprime 3 (rank s k) := ((by decide : Nat.Coprime 3 2).pow_right _).mul_right
    ((by decide : Nat.Coprime 3 7).pow_right _)
  have h8 : 8 ∣ rank s k := dvd_mul_of_dvd_left (show 2^3 ∣ 2^(s+3) from pow_dvd_pow _ (by omega)) _
  have nn : 0<n := by
    obtain ⟨j,r⟩ := shape
    have := Nat.le_of_dvd (by unfold rank;positivity) h8
    nlinarith
  exact localDir two th (fu U) (fu V) sq nm o (by unfold rank;positivity) h8
    (Nat.le_of_dvd nn dv) con cp shape
end LucasTwoGate
