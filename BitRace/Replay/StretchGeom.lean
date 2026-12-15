import BitRace.Replay.StretchSeeker

/-! Honest hits from the unbounded digit source. For n the geometric
sum at a radix power, the scanner selects just that power. If its
exponent is even, the geometric sum at the square root is a strict
factor whenever the key is odd and nontrivial. -/
namespace BitRace.PowerClass.Stretch.Sparse.Seek
open Finset
variable {K J n h s : ℕ}

def total (x h : ℕ) : ℕ := ∑ i ∈ range h, x^i

theorem recurrence (x h : ℕ) :
    total x (h+1)=1+x*total x h := by
  rw [total,geom_sum_succ,total,add_comm]

theorem constant (hk : 0<K) (s h : ℕ) :
    total ((2^K)^(s+1)) (h+1)%2^K=1 := by
  rw [recurrence,pow_succ',mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.one_lt_two_pow hk.ne')]

theorem actual (hk : 0<K) (hs : s+1<J) (h : ℕ) :
    seed K J (total ((2^K)^(s+1)) (h+2)) true=(2^K)^(s+1) := by
  have one := constant hk s h
  exact selects hs hk (by rw [one];decide) (recurrence _ _)

theorem exact_test {key : Bits} (odd : Odd n) [NeZero n] (keylen : 2 ≤ nat key)
    (hk : 0<K) (hs : s+1<J) (hn : n=total ((2^K)^(s+1)) (nat key)) :
    Atlas.hit K J ((seed K J n true : ℕ) : ZMod n) key=true := by
  have choice : seed K J n true=(2^K)^(s+1) := by
    rw [hn]
    obtain ⟨h,eq⟩ := Nat.exists_eq_add_of_le keylen
    rw [eq,Nat.add_comm 2]
    exact actual hk hs h
  rw [Atlas.sum_zero odd,choice]
  have e := congrArg (fun u : ℕ => (u : ZMod n)) hn
  simpa only [total,Nat.cast_sum,Nat.cast_pow,ZMod.natCast_self] using e.symm

theorem multiplicative {t : ℕ} (lt : 1<t) (odd : Odd h) :
    total t h ∣ total (t^2) h := by
  have sq : 1<t^2 := one_lt_pow₀ lt (by decide)
  have div : t+1 ∣ t^h+1 := by
    simpa using Odd.nat_add_dvd_pow_add_pow t 1 odd
  obtain ⟨q,div⟩ := div
  have formula {x : ℕ} (pos : 1<x) : total x h * (x-1)+1=x^h := by
    simpa only [Nat.sub_add_cancel pos.le,total] using geom_sum_mul_add (x-1) h
  have reg : t^2-1=(t-1)*(t+1) := by
    apply Nat.sub_eq_of_eq_add
    have eq := Nat.sub_add_cancel lt.le
    nlinarith [congrArg (fun x => x*t) eq]
  refine ⟨q, Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt sq) (Nat.add_right_cancel (m:=1) ?_)⟩
  calc
    total (t^2) h * (t^2-1)+1 = (t^h)^2 := by rw [formula sq,← pow_mul,mul_comm 2, pow_mul]
    _ = total t h * (t-1) * ((t+1)*q)+1 := by rw [← div,← formula lt];ring
    _ = total t h * q * (t^2-1)+1 := by rw [reg];ring

theorem proper_factor {t : ℕ} (lt : 1<t) (big : 2≤h) :
    1<total t h ∧ total t h<total (t^2) h := by
  constructor
  · obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le big
    rw [e,add_comm 2,recurrence,recurrence]
    have : 0 < t * (1 + t * total t i) := by positivity
    omega
  · apply Finset.sum_lt_sum
    · intro i _
      exact Nat.pow_le_pow_left (by nlinarith : t≤t^2) _
    · exact ⟨1,mem_range.mpr big,by simpa using (show t<t^2 by nlinarith)⟩

theorem composite {t : ℕ} (lt : 1<t) (odd : Odd h) (big : 2≤h) :
    ¬(total (t^2) h).Prime := by
  intro prime
  obtain ⟨pa,pb⟩ := proper_factor lt big
  have hd := (Nat.dvd_prime prime).mp (multiplicative lt odd)
  omega

theorem square_hit {key : Bits} [NeZero n] (on : Odd n)
    (hk : 0<K) (hs : 2*(s+1)<J) (prime : (nat key).Prime) (oh : Odd (nat key))
    (hn : n=total (((2^K)^(s+1))^2) (nat key)) :
    Atlas.hit K J ((seed K J n true : ℕ) : ZMod n) key=true ∧ ¬n.Prime := by
  constructor
  · apply exact_test on prime.two_le hk (show (2*s+1)+1<J by omega)
    rw [hn,← pow_mul,show (s+1)*2=2*s+1+1 by omega]
  · rw [hn]
    exact composite (one_lt_pow₀ (Nat.one_lt_two_pow hk.ne') (by omega)) oh prime.two_le

end BitRace.PowerClass.Stretch.Sparse.Seek
