import BitRace.Replay.StretchObserve

/-! Exact finite fields left by the scan: selected matrix data,
unit guard, and high bit of the shifted progress marker. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend
open Wheel

variable {K J : ℕ} {a : Duo}

theorem last_tag (e : Wire K) (s : Bool) (q : Glance K)
    (a : Duo) (n p J : ℕ) :
    (viewed e s q J a n p).2.2.2 = bit ((q.2.2.2.toNat+2*p)/2^J) := by
  induction J generalizing p n q a with
  | zero =>
    rw [pow_zero,Nat.div_one,(bit_inc _ _).1]
    rfl
  | succ j ih =>
    rw [head_step,ih,pow_succ' 2,← Nat.div_div_eq_div_mul,(bit_inc q.2.2.2 p).2]
    change bit (((bit p).toNat+2*(p/2))/2^j) = bit (p/2^j)
    rw [bit_lift]

theorem recorded (e : Wire K) (s : Bool) (q : Glance K)
    (a : Duo) (n p J : ℕ) :
    (viewed e s q J a n p).1 = (digits (2^K) J a).foldl (record K) q.1 := by
  induction J generalizing p n q a with
  | zero => rfl
  | succ j ih => rw [head_step,ih];rfl

theorem stuck_low (e : Wire K) (s : Bool) (q : Glance K) {d : Pair (2^K)}
    (x : q.2.1=some d) (a : Duo) (n p J : ℕ) :
    (viewed e s q J a n p).2.1 = some d := by
  induction J generalizing p n q a with
  | zero => exact x
  | succ j ih => rw [head_step];apply ih;simp [scanDigit,x]

theorem true_info (e : Wire K) (s : Bool) (hj : 0<J) (a : Duo) (n p : ℕ) :
    writeInfo (viewed e s (glance0 K) J a n p) = advice K J a := by
  rw [writeInfo,recorded]
  cases J with
  | zero => omega
  | succ j =>
    rw [head_step,stuck_low _ _ _ (d:=hold _ (lowPair (2^K) a)) rfl]
    rfl

theorem unit_flag (e : Wire K) (s : Bool) (q : Glance K)
    (hk : 8≤K) (sz : padded (2^K) J a) (n p : ℕ) :
    (viewed e s q J a n p).2.2.1=true ↔
    q.2.2.1=true ∧ height a ≤ (q.2.1.isNone.toNat:ℤ) := by
  have hb : 6≤(2:ℤ)^K := (by decide : (6:ℤ)≤2^8).trans (pow_le_pow_right₀ (by decide) hk)
  induction J generalizing p n q a with
  | zero =>
    rw [no_room sz]
    have h : height zero ≤ (q.2.1.isNone.toNat:ℤ) := by simp [height,zero]
    rw [and_iff_left h]
    rfl
  | succ j ih =>
    rw [head_step]
    have h4 : 4≤(2:ℤ)^K := by omega
    refine (ih _ (drop h4 sz) _ _).trans ?_
    rw [low_test (a:=a) hb]
    simp [scanDigit,and_assoc]

end BitRace.PowerClass.Stretch.Sparse.Descend
