import RecoverTrace
import RecoverMean

/-! 消去二部后的独立素阶入口，以及差分链使用的加法公式。 -/
namespace BitRace.Recover
open BitRace.Hidden

theorem diff {K : Type*} [CommRing K] {x v : K} (unit : x*v=1) (i j : ℕ) :
    D (x+v) (i+j) * D (x+v) j - D (x+v) i = D (x+v) (i+j+j) := by
  rw [traceD unit,traceD unit,traceD unit,traceD unit]
  simp only [pow_add]
  have e : x^j*v^j=1 := by rw [← mul_pow,unit,one_pow]
  linear_combination (x^i+v^i)*e

theorem oddLocal {p r : ℕ} {K : Type*} [Field K] [Fact p.Prime] [CharP K p]
    [IsAlgClosed K] (t : K) (stable : t^p=t) (two : (2:K) ≠ 0)
    (rp : r.Prime) (unit : t-2 ≠ 0) (hit : D t r=2) :
    r ∣ p-1 ∨ r ∣ p+1 := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (t^2-4) (by decide : 0 < (2:ℕ))
  let x := (t+b)/2
  let v := (t-b)/2
  have eq : x+v=t := by unfold x v; field_simp; ring
  have h : x*v=1 := by unfold x v; field_simp; linear_combination -hb
  rw [← eq] at unit hit stable
  rw [traceD h] at hit
  have g : x^r*v^r=1 := by rw [← mul_pow,h,one_pow]
  have y : (x^r-1)^2=0 := by linear_combination x^r*hit-g
  have top : x^r=1 := sub_eq_zero.mp (sq_eq_zero_iff.mp y)
  have ht := (Nat.dvd_prime rp).mp (orderOf_dvd_of_pow_eq_one top)
  rcases ht with e|e
  · have xo := pow_orderOf_eq_one x
    rw [e,pow_one] at xo
    rw [xo,one_mul] at h
    exact (unit (by rw [xo,h]; ring)).elim
  · have z := sign h stable
    rwa [e] at z

theorem onlyR {n r : ℕ} (pos : 1<n) (odd : ¬ 2 ∣ n)
    (rp : r.Prime) (dv : r ∣ n+1) (t : ZMod n)
    (unit : IsUnit (t-2)) (hit : D t r=2) (screen : Screen n r) : n.Prime := by
  let p := n.minFac
  have pr : p.Prime := Nat.minFac_prime (by omega)
  have pn : p ∣ n := Nat.minFac_dvd n
  have : Fact p.Prime := ⟨pr⟩
  let L := AlgebraicClosure (ZMod p)
  let f := ZMod.castHom pn (ZMod p)
  let g := algebraMap (ZMod p) L
  have u := unit.map (g.comp f)
  rw [map_sub,map_ofNat] at u
  have ht := congrArg (g.comp f) hit
  rw [(mapTrace _ _ _).1,map_ofNat] at ht
  have two : (2:L) ≠ 0 := by
    intro h
    have z : ((2:ℕ):L)=0 := by simpa using h
    have d := (CharP.cast_eq_zero_iff L p _).mp z
    exact odd (((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left pr.ne_one) ▸ pn)
  have signs := oddLocal (g (f t)) (by rw [← map_pow,ZMod.pow_card]) two rp u.ne_zero ht
  obtain ⟨q,eq⟩ := pn
  by_cases one : q=1
  · rwa [eq,one,mul_one]
  have pq : 1<q := by
    have zq : q ≠ 0 := by intro e; rw [e,mul_zero] at eq; omega
    omega
  obtain ⟨x,v,l,d,a⟩ := complementary eq pr.one_lt pq dv signs
  exact (screen x v l d a).elim

end BitRace.Recover
