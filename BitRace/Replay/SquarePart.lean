import BitRace.Replay.StripPower

/-! n−1 含大平方时的两个端点判据。只比较 v 与 T 的大小，
    无平方根、判别式、互素检查及后继侧迹。 -/

namespace BitRace.ShortOrder.SquarePart
open EF.Criterion Replay.Composite PlusTrace.EuclidStrip.Single
variable {q k n v a T : ℕ}

/-- 可见因子迫使 v 至少等于 T。等号例 T³+1 确实有因子 T+1。 -/
theorem blocked (ht : 0 < T) (eq : n-1=T^2*v) (hn : 1<n) (small : v < T) :
    ¬ Visible n T := by
  intro h
  have he : n = T*(T*v)+1 := by rw [← mul_assoc,← sq,← eq];omega
  obtain ⟨x,y,hx,le,prod⟩ := split_visible he h
  have hxy : T*v=T*(x*y)+(x+y) := by
    apply Nat.eq_of_mul_eq_mul_left ht
    nlinarith only [prod,he]
  have lt : x*y < v := by
    by_contra! hh
    have := Nat.mul_le_mul_left T hh
    omega
  have sum : T ≤ x+y := by
    have hh := Nat.mul_le_mul_left T lt
    rw [Nat.mul_succ] at hh
    omega
  have : x+y ≤ x*y+1 := by nlinarith
  omega

def probe (n a T v : ℕ) :=
  let x := (a:ZMod n)^(v*T)
  decide (x ≠ 1 ∧ x^T=1)

theorem sound (hq : q.Prime) (hn : 1<n) (eq : n-1=(q^k)^2*v)
    (small : v < q^k) (hit : probe n a (q^k) v = true) : n.Prime := by
  cases k with
  | zero => simp at eq small;omega
  | succ j =>
    have pos := hq.pos
    obtain ⟨y,h⟩ := obtain_power (r := j+1) (d := j) (v := v) (a := a) hn hq hit
    have he : n=q^(j+1+1)*(q^j*v)+1 := by
      rw [sq,← pow_add] at eq
      rw [← mul_assoc,← pow_add,show j+1+1+j=j+1+(j+1) by omega,← eq];omega
    by_contra bad
    obtain ⟨x,lo,lt,dv,mod⟩ := visible_power hq he h bad
    have down : q^(j+1) ∣ x-1 := dvd_trans (pow_dvd_pow q (by omega : j+1 ≤ j+1+1)) mod
    exact blocked (pow_pos pos _) eq hn small ⟨x,lo,lt,dv,down⟩

theorem iff_prime (hq : q.Prime) (hn : 1<n) (eq : n-1=(q^k)^2*v)
    (small : v < q^k) (lo : 0<a) (lt : a<n) :
    probe n a (q^k) v = true ↔ n.Prime ∧ (a:ZMod n)^(v*q^k) ≠ 1 := by
  refine ⟨fun hit => ⟨sound hq hn eq small hit,(of_decide_eq_true hit).1⟩,?_⟩
  rintro ⟨hp,ne⟩
  have : Fact n.Prime := ⟨hp⟩
  have nz : (a:ZMod n) ≠ 0 := fun e => Nat.not_dvd_of_pos_of_lt lo lt
    ((ZMod.natCast_eq_zero_iff _ _).mp e)
  apply decide_eq_true
  refine ⟨ne,?_⟩
  rw [← pow_mul,show v*q^k*q^k=(q^k)^2*v by ring,← eq,ZMod.pow_card_sub_one_eq_one nz]

theorem over_cube (eq : n-1=T^2*v) (hn : 1<n) (small : v < T) : n < T^3 := by
  have pos : 0<v := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at eq
    omega
  have mul := Nat.mul_le_mul_left (T^2) small
  rw [Nat.mul_succ,← pow_succ,show (2:ℕ)+1=3 by decide] at mul
  have := Nat.pow_le_pow_left (by omega : 2≤T) 2
  omega

end BitRace.ShortOrder.SquarePart
