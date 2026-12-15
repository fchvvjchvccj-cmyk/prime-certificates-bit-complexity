import BitRace.Replay.SignedShift

/-! 完整二幂段放在最前。从奇部的幂出发，每轮只需保留当前值。
    若底数是平方剩余，实际阶的二部可以小于输入的二部。 -/

namespace BitRace.ShortOrder.Prefix.Shift

variable {n s t u a : ℕ}

def stride (neg : Bool) := if neg then 2 else 1
def sign (n : ℕ) (neg : Bool) : ZMod n := if neg then -1 else 1

structure Cursor where
  neg : Bool
  h : ℕ
  f : ℕ

def Cursor.e (v : Cursor) := stride v.neg * v.h

/-- 只在仍有机会取得负根时继续平方。没有表索引和回读。 -/
def rise (x : ZMod n) : ℕ → Option ℕ
  | 0 => none
  | k+1 =>
    if x = -1 then some 0
    else if k = 0 ∨ x = 1 then none
    else (rise (x*x) k).map Nat.succ

def boot (n a u s : ℕ) : Option Cursor :=
  let x := (a : ZMod n)^u
  if x = 1 then some ⟨false,u,1⟩
  else (rise x s).map fun j => ⟨true,u*2^j,2^(j+1)⟩

theorem rise_found {x : ZMod n} (ok : rise x s = some t) :
    t < s ∧ x^(2^t) = -1 := by
  induction s generalizing x t with
  | zero => contradiction
  | succ s ih =>
    rw [rise] at ok
    split at ok
    next h =>
      simp only [Option.some.injEq] at ok
      exact ⟨by omega,by rw [← ok]; simpa using h⟩
    split at ok
    case isTrue => contradiction
    obtain ⟨j,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨hj,p⟩ := ih h
    exact ⟨by omega,by rw [pow_succ',pow_mul,sq]; exact p⟩

theorem rise_complete (hp : n.Prime) {x : ZMod n}
    (nz : x ≠ 1) (one : x^(2^s) = 1) : ∃ t, rise x s = some t := by
  let : Fact n.Prime := ⟨hp⟩
  induction s generalizing x with
  | zero => exact (nz (by simpa using one)).elim
  | succ s ih =>
    rw [rise]
    by_cases minus : x = -1
    · exact ⟨0,by simp [minus]⟩
    have different : x*x ≠ 1 := by
      intro eq
      have sqeq : x^2 = (1 : ZMod n)^2 := by simpa [sq] using eq
      exact minus ((sq_eq_sq_iff_eq_or_eq_neg.mp sqeq).resolve_left nz)
    rw [pow_succ',pow_mul,sq] at one
    have nonempty : s ≠ 0 := by rintro rfl; exact different (by simpa using one)
    obtain ⟨t,hit⟩ := ih different one
    exact ⟨t+1,by simp [minus,nz,nonempty,hit]⟩

/-- 成功时的总指数刚好是保留二部乘以原余因子。 -/
theorem opened {v : Cursor} (ok : boot n a u s = some v) :
    v.e = v.f*u ∧ v.f ∣ 2^s ∧ (v.neg = false → v.f = 1) ∧
    (a : ZMod n)^v.h = sign n v.neg := by
  simp only [boot] at ok
  split at ok
  next yes =>
    obtain rfl := Option.some.inj ok
    simp [Cursor.e,stride,sign,yes]
  next =>
    obtain ⟨j,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨lt,root⟩ := rise_found h
    exact ⟨by simp only [Cursor.e,stride,ite_true,pow_succ]; ring,
      pow_dvd_pow _ lt,by simp,by simpa [sign,pow_mul] using root⟩

theorem boot_complete (hp : n.Prime) (ha : 0 < a) (lt : a < n)
    (eq : u*2^s = n-1) : ∃ v, boot n a u s = some v := by
  let : Fact n.Prime := ⟨hp⟩
  have nz : (a : ZMod n) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt ha lt ((ZMod.natCast_eq_zero_iff _ _).mp h)
  rw [boot]
  split
  · exact ⟨_,rfl⟩
  next h =>
    obtain ⟨j,hit⟩ := rise_complete hp h
      (show ((a : ZMod n)^u)^(2^s) = 1 by
        rw [← pow_mul,eq]; exact ZMod.pow_card_sub_one_eq_one nz)
    rw [hit]
    exact ⟨_,rfl⟩

/-- 根与总指数的关系。 -/
theorem total {v : Cursor} (h : (a : ZMod n)^v.h = sign n v.neg) :
    (a : ZMod n)^v.e = 1 := by
  rw [Cursor.e,mul_comm,pow_mul,h]
  cases v.neg <;> simp [sign,stride]

end BitRace.ShortOrder.Prefix.Shift
