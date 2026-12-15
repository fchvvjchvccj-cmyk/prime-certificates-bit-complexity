import RecoverGrid

/-! 只核对被投影的标量，不信任外部给出的因子或投影过程。 -/
namespace BitRace.Recover
open BitRace.Hidden

theorem compose {K : Type*} [Field K] {x y : K} (u : x*y=1) (a b : ℕ) :
    D (D (x+y) a) b = D (x+y) (a*b) := by
  have p : x^a*y^a=1 := by rw [← mul_pow,u,one_pow]
  rw [traceD u,traceD p,traceD u,pow_mul,pow_mul]

theorem shortLocal {p s k : ℕ} {K : Type*} [Field K] [Fact p.Prime] [CharP K p]
    [IsAlgClosed K] (t : K) (stable : t^p=t) (odd : (-1:K) ≠ 1)
    (nz : ((2*k+1:ℕ):K) ≠ 0) (rp : (2*k+1).Prime)
    (unit : D t (2^s) ≠ 0) (hit : D (D t (2^s)) (2*k+1)=0) :
    2^(s+2)*(2*k+1) ∣ p-1 ∨ 2^(s+2)*(2*k+1) ∣ p+1 := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (t^2-4) (by decide : 0 < (2:ℕ))
  have h2 : (2:K) ≠ 0 := by intro h; exact odd (by linear_combination -h)
  let x := (t+b)/2
  let v := (t-b)/2
  have eq : x+v=t := by unfold x v; field_simp; ring
  have h : x*v=1 := by unfold x v; field_simp; linear_combination -hb
  have double : D t (2^(s+1))=(D t (2^s))^2-2 := by
    rw [← eq,pow_succ,← compose h]
    simp only [D]
    ring
  rw [← folded] at hit
  have z : W (D t (2^(s+1))) k=0 := by
    rw [double]
    exact (mul_eq_zero.mp hit).resolve_left unit
  obtain ⟨e,gt,d,signs⟩ := fromScalar t stable odd nz z
  have he := (Nat.dvd_prime rp).mp d
  rcases he with he|he
  · omega
  · rwa [he] at signs

theorem localD {n p s k : ℕ} (pr : p.Prime) (pn : p ∣ n) (odd : ¬ 2 ∣ n)
    (rp : (2*k+1).Prime) (dv : 2*k+1 ∣ n+1)
    (t : ZMod n) (unit : IsUnit (D t (2^s))) (hit : D (D t (2^s)) (2*k+1)=0) :
    2^(s+2)*(2*k+1) ∣ p-1 ∨ 2^(s+2)*(2*k+1) ∣ p+1 := by
  have : Fact p.Prime := ⟨pr⟩
  let L := AlgebraicClosure (ZMod p)
  let f := ZMod.castHom pn (ZMod p)
  let g := algebraMap (ZMod p) L
  have h : ((2*k+1:ℕ):L) ≠ 0 := by
    intro e
    have d := (CharP.cast_eq_zero_iff L p _).mp e
    exact pr.not_dvd_one (by simpa using Nat.dvd_sub (dvd_trans d dv) pn)
  have u := unit.map (g.comp f)
  rw [(mapTrace _ _ _).1] at u
  apply shortLocal (g (f t)) _ _ h rp u.ne_zero
  · have ht := congrArg (g.comp f) hit
    rw [(mapTrace _ _ _).1,(mapTrace _ _ _).1,map_zero] at ht
    exact ht
  · rw [← map_pow,ZMod.pow_card]
  · intro neg
    have z : ((2:ℕ):L)=0 := by push_cast; linear_combination -neg
    have d := (CharP.cast_eq_zero_iff L p _).mp z
    exact odd (((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left pr.ne_one) ▸ pn)

def Screen (n m : ℕ) := ∀ x : ℕ, 1<x → x<n → x ∣ n → ¬ x ≡ 1 [MOD m]

theorem auxPrime {r h : ℕ} (pos : 1<r) (free : ¬3 ∣ r)
    (z : ZMod r) (ok : (z^(3^h))^2+z^(3^h)+1=0)
    (screen : Screen r (3^(h+1))) : r.Prime := by
  let p := r.minFac
  have pr : p.Prime := Nat.minFac_prime (by omega)
  have dv := Nat.minFac_dvd r
  rcases (Nat.le_of_dvd (by omega : 0<r) dv).eq_or_lt with eq|lt
  · exact eq ▸ pr
  · exact (screen p pr.one_lt lt dv (auxAll pr dv free z ok)).elim

theorem certify {n s k h : ℕ} (pos : 1<n) (odd : ¬ 2 ∣ n)
    (kp : 1<2*k+1) (free : ¬3 ∣ 2*k+1) (z : ZMod (2*k+1))
    (ok : (z^(3^h))^2+z^(3^h)+1=0) (first : Screen (2*k+1) (3^(h+1)))
    (dv : 2^(s+2)*(2*k+1) ∣ n+1)
    (t : ZMod n) (unit : IsUnit (D t (2^s))) (hit : D (D t (2^s)) (2*k+1)=0)
    (second : Screen n (2^(s+2)*(2*k+1))) : n.Prime := by
  have rp := auxPrime kp free z ok first
  let p := n.minFac
  have pr : p.Prime := Nat.minFac_prime (by omega)
  have pn : p ∣ n := Nat.minFac_dvd n
  have signs := localD pr pn odd rp (dvd_trans (dvd_mul_left _ _) dv) t unit hit
  obtain ⟨q,eq⟩ := pn
  by_cases one : q=1
  · rwa [eq,one,mul_one]
  have pq : 1<q := by
    have zq : q ≠ 0 := by intro e; rw [e,mul_zero] at eq; omega
    omega
  obtain ⟨x,g,l,d,a⟩ := complementary eq pr.one_lt pq dv signs
  exact (second x g l d a).elim

end BitRace.Recover
