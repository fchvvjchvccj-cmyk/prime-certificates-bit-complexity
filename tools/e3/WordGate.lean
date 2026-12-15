import tools.e3.OddLucas

/-! 保留所有短字的逐字布尔语义。全零字时，即使间距为奇也能利用低阶。 -/
namespace BitRace.Replay.Composite.WordGate

open BitRace.EF.Criterion BitRace.ShortOrder Spaced
variable {n a k p e f c : ℕ} {auth : ℕ → Bool} {l : List ℕ} {seen : Bool}

theorem unpaid (h : (Prefix.scan auth n a l e f c seen).gcd = none) :
    (Prefix.scan auth n a l e f c seen).yes = false := by
  have last (e c : ℕ) (s : Bool) (u : (Prefix.finish n a e c s).gcd = none) :
      (Prefix.finish n a e c s).yes = false := by
    cases s <;> simp [Prefix.finish,Prefix.pay,Prefix.withPower] at *
    split at u <;> simp_all [Prefix.reject]
  induction l generalizing e f c seen with
  | nil =>
    revert h
    rw [Prefix.scan]
    split
    next => exact last _ _ _
    next => split <;> exact fun _ => rfl
  | cons q l ih =>
    revert h
    rw [Prefix.scan]
    split
    next => exact last _ _ _
    split
    case isFalse => exact fun _ => rfl
    split
    case isFalse => exact fun _ => rfl
    simp only [Prefix.withPower,Prefix.withCheck]
    split
    next => exact fun h => ih h
    next =>
      split
      next => exact fun h => ih h
      next => exact fun _ => rfl

theorem small (safe : ∀ q, auth q = true → Nat.Prime q)
    (hs : orderOf (a : ZMod n)^2 ≤ n) :
    (Prefix.test auth n a l).yes = false := by
  by_contra! h
  have hp := Prefix.sound safe (Bool.eq_true_of_not_eq_false h)
  have ht : 0 < a ∧ a < n := by
    by_contra no
    rw [Prefix.test,ite_eq_right no] at h
    exact h rfl
  have unit := Nat.ModEq.pow_totient
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht.1 ht.2)).symm
  rw [Nat.totient_prime hp,Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt] at unit
  have hg := Request.low_test (l := l) hp.one_lt safe unit hs
  rw [Prefix.test,ite_eq_left ht] at h hg
  exact h (unpaid hg)

/-- 在商轨上只需比较最高位以下的各位。它不是对 n 的合数判据。 -/
def matchTop (n u : ℕ) := decide (16 ≤ n.size ∧ n = u + 2^(n.size-1))

theorem order_small {u w : ℕ} (hk : 0 < k) (hu : 0 < u)
    (he : n = 2^k*u+1) (hit : matchTop n u = true) :
    orderOf (↑(2^w : ℕ) : ZMod n)^2 ≤ n := by
  obtain ⟨hb,hd⟩ := of_decide_eq_true hit
  have hk' : k < n.size := Nat.lt_size.mpr (by have := Nat.le_mul_of_pos_right (2^k) hu; omega)
  let j := n.size-1
  have eq : (2^k-1)*n + 1 = 2^(k+j) := by
    rw [pow_add,Nat.sub_mul,one_mul]
    have hx : 2^k*n = 2^k*2^j + (n-1) := by
      calc
        _ = 2^k*(u+2^j) := congrArg (2^k*·) hd
        _ = _ := by rw [mul_add,add_comm,show n-1 = 2^k*u by omega]
    rw [hx]
    have : 0 < 2^k*2^j := by positivity
    omega
  have hpow : (2 : ZMod n)^(k+j) = 1 := by
    have h : (2:ℕ)^(k+j) ≡ 1 [MOD n] := by rw [← eq]; simp [Nat.ModEq]
    simpa using power_one_iff.mpr h
  have hv : orderOf (↑(2^w : ℕ) : ZMod n) ∣ k+j := by
    apply orderOf_dvd_of_pow_eq_one
    push_cast
    rw [← pow_mul,mul_comm,pow_mul,hpow,one_pow]
  have hl : orderOf (↑(2^w : ℕ) : ZMod n) ≤ 2*n.size :=
    (Nat.le_of_dvd (by omega) hv).trans (by unfold j; omega)
  apply (Nat.pow_le_pow_left hl 2).trans
  have ht := Alternating.order_bound hb
  rw [pow_succ] at ht
  have lo := Nat.lt_size.mp (show n.size-1 < n.size by omega)
  have hh : 2^n.size ≤ 2*n := by
    rw [show 2^n.size = 2^(n.size-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    omega
  have := Nat.mul_le_mul_left ((2*n.size)^2) (show 2 ≤ 2*n.size by omega)
  omega

def check (auth : ℕ → Bool) (n u : ℕ) (z : Bits) (l : List ℕ) :=
  if z = Request.sample n ∧ matchTop n u = true then false
  else Prefix.Zero.check auth n (OrderSample.base z) l

theorem check_eq {u : ℕ} (hk : 0 < k) (hu : 0 < u) (he : n = 2^k*u+1)
    (safe : ∀ q, auth q = true → Nat.Prime q) (z : Bits) :
    check auth n u z l = (Prefix.test auth n (OrderSample.base z) l).yes := by
  rw [check]
  split
  next h =>
    rw [h.1,Request.sample,Request.zeros]
    exact (small safe (order_small hk hu he h.2)).symm
  next => exact Prefix.Zero.check_eq safe

theorem matches_rep (hk : 1 ≤ k) (hp : 3 ≤ p)
    (hb : 16 ≤ (rep (2^k) p).size) :
    let n := rep (2^k) p
    matchTop n ((n-1)/2^k) = true := by
  let X := 2^k
  let u := rep X (p-1)
  have hx : 1 < X := one_lt_pow₀ (by decide) (by omega)
  have he : rep X p = X*u+1 := by
    unfold u
    conv => lhs; arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ p)]
    rw [rep]
  have hm : (X-1)*u+1 = X^(p-1) := geom hx _
  change matchTop (rep X p) ((rep X p-1)/X) = true
  apply decide_eq_true
  refine ⟨hb,?_⟩
  rw [show (rep X p).size = k*(p-1)+1 from size_eq hk (by omega),
    Nat.add_sub_cancel,pow_mul,he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]
  change X*u+1 = u+X^(p-1)
  rw [← hm,Nat.sub_mul,one_mul]
  have := Nat.le_mul_of_pos_left u (show 0 < X by omega)
  omega

/-- 改从奇商 u 开始正向平方时，无需 q 或三十次分解。 -/
theorem quotient_index {u i : ℕ} {v : List ℕ} (hn : 1 < n) (ho : n%2 = 1)
    (he : n = 2^k*u+1) (hv : Chain v) (hi : v[i]? = some u) :
    n.size-1 ≤ k+i := by
  have hb : 1 < n.size := Nat.lt_size.mpr (by omega)
  have hlow := Nat.lt_size.mp (show n.size-1 < n.size by omega)
  have heven : 2 ∣ 2^(n.size-1) := dvd_pow_self _ (by omega)
  have h : 2^(n.size-1) ≤ 2^(k+i) := by
    rw [pow_add]
    exact le_trans (by omega : 2^(n.size-1) ≤ 2^k*u)
      (Nat.mul_le_mul_left _ (hv.exponent_le _ _ hi))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/-- 同一路径上允许 b/6 次免费写入。此处必须显式产生奇商指数。 -/
theorem quotient_slow {S : Type} (B : WordScan.Backend S) {C u i : ℕ}
    (hb : 300 ≤ n.size) (hc : C ≤ n.size) (hk : 8*k ≤ n.size)
    (hn : 1 < n) (ho : n%2 = 1) (he : n = 2^k*u+1)
    {v : List ℕ} (hv : Chain v) (hi : v[i]? = some u)
    {z : Bits} (hz : z.length = WordScan.width n.size)
    (pay : n.size*(i-n.size/6) ≤ B.work n z) :
    ¬ B.Deadline n C ∧ (z++[false]).length ≤ budget n.size ∧
      (B.tree n).accept (z++[false]) = false ∧
      CM.V n.size + C < (B.tree n).time (z++[false])+1 := by
  have := quotient_index hn ho he hv hi
  have h : 2*n.size+27 < 3*(i-n.size/6) := by omega
  have h₁ := Nat.mul_lt_mul_of_pos_left h (show 0 < n.size by omega)
  have h₂ := CM.U_upper n.size
  have h₃ := CM.V_le_U n.size
  have h₄ : CM.V n.size+C < B.work n z := by nlinarith only [hc,h₁,h₂,h₃,pay]
  obtain ⟨bad,time,len⟩ := B.probe n z hz
  refine ⟨fun d => ?_,len,bad,by omega⟩
  have := d _ hz
  omega

end BitRace.Replay.Composite.WordGate
