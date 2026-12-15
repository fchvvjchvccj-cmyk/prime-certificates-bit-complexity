import RaceRouteReplay
import BitRace.EF.Criterion.Decision
import BitRace.Replay.Composite.Power
import BitRace.Replay.SignedBoot

/-! 与后继二幂迹判据方向相反的前驱分支。负根见证与判别式相互独立。
    选底数只读模 120 的余数。没有命中的情况留给其他分支。 -/

namespace BitRace.Replay.Mirror

open EF.Criterion Composite

variable {n u s a r : ℕ}

def choose (n : ℕ) : Option ℕ :=
  if n%8 = 5 then some 2
  else if n%3 = 2 then some 3
  else if n%5 = 2 ∨ n%5 = 3 then some 5
  else none

theorem mod_table (n : ℕ) : choose (n%120) = choose n := by
  unfold choose
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 120),Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 120),
    Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 120)]

theorem choose_neg (h4 : n%4 = 1) (hc : choose n = some a) :
    jacobiSym (a : ℤ) n = -1 := by
  have h₂ : n%2 = 1 := by omega
  have small {m : ℕ} (h : m%8 = 3 ∨ m%8 = 5) : jacobiSym (2:ℤ) m = -1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),← ZMod.natCast_mod m 8]
    rcases h with h | h <;> rw [h] <;> rfl
  have flip {x : ℕ} (hx : x%2 = 1) :
      jacobiSym (x:ℤ) n = jacobiSym ((n%x:ℕ):ℤ) x := by
    rw [← jacobiSym.quadratic_reciprocity_if hx h₂, ite_eq_right (by omega),
      jacobiSym.mod_left (n:ℤ) x, ← Int.natCast_mod]
  rw [choose] at hc
  split at hc
  next h =>
    obtain rfl := Option.some.inj hc
    exact small (.inr h)
  split at hc
  next h =>
    obtain rfl := Option.some.inj hc
    rw [flip (by decide),h]
    exact small (.inl rfl)
  split at hc
  next h =>
    obtain rfl := Option.some.inj hc
    rw [flip (by decide)]
    rcases h with h|h
    · rw [h]
      exact small (.inr rfl)
    · rw [h,← jacobiSym.quadratic_reciprocity_if (by decide : 3%2=1) (by decide : 5%2=1),
        ite_eq_right (by decide),jacobiSym.mod_left ((5:ℕ):ℤ) 3]
      exact small (m := 3) (.inl rfl)
  contradiction

theorem neg_ne (hn : 2 < n) : (-1 : ZMod n) ≠ 1 := by
  intro h
  have dz : (2 : ZMod n) = 0 := by
    rw [← one_add_one_eq_two]
    exact (congrArg (fun x : ZMod n => x+1) h.symm).trans (neg_add_cancel _)
  have dv : n ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using dz)
  exact hn.not_ge (Nat.le_of_dvd (by decide) dv)

/-- 负根保证二幂阶。底数的投影指数可以与剩余商不同。 -/
theorem witness (hn : 2 < n) {x : ZMod n} (hx : x^(2^r) = -1) :
    PowerWitness n 2 r x.val := by
  let : NeZero n := ⟨by omega⟩
  have sqeq : x^(2^(r+1)) = 1 := by rw [pow_succ,pow_mul,hx]; norm_num
  have nz : 0 < x.val := by
    by_contra! h
    have z : x = 0 := by rw [← ZMod.natCast_zmod_val x,show x.val = 0 by omega,Nat.cast_zero]
    rw [z,zero_pow (by positivity)] at sqeq
    have dv : n ∣ 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using sqeq.symm)
    have := Nat.le_of_dvd (by decide) dv
    omega
  refine ⟨nz,ZMod.val_lt x,power_one_iff.mp ?_,fun h => neg_ne hn ?_⟩
  · rwa [ZMod.natCast_zmod_val]
  · rw [← hx,← ZMod.natCast_zmod_val x]
    exact power_one_iff.mpr h

def branch (n a F u : ℕ) : Bool :=
  if h : 0 < n then
    letI : NeZero n := ⟨h.ne'⟩
    if LargeOrder.hit F u then false else decide ((a : ZMod n)^(n/2) = -1)
  else false

theorem exact_branch (hn : 2 < n) (eq : n = 2^(r+1)*u+1) (cube : n < (2^(r+1))^3)
    (jac : jacobiSym (a:ℤ) n = -1) :
    branch n a (2^(r+1)) u = true ↔ n.Prime := by
  have pos : 0 < n := by omega
  let : NeZero n := ⟨pos.ne'⟩
  rw [branch,dite_eq_left pos]
  by_cases hit : LargeOrder.hit (2^(r+1)) u = true
  · have bad := (hit_sound (by positivity) eq (LargeOrder.hit_iff.mp hit)).2
    simp [hit,bad]
  simp only [ite_eq_right hit,decide_eq_true_eq]
  constructor
  · intro neg
    have half : n/2 = u * 2^r := by
      rw [pow_succ,show 2^r*2*u = 2*(u*2^r) by ring] at eq
      omega
    rw [half,pow_mul] at neg
    exact cubic_power Nat.prime_two eq cube (witness hn neg) (mt LargeOrder.hit_iff.mpr hit)
  · intro hp
    rw [← PlusTrace.Prefix.euler hp,jac,Int.cast_neg,Int.cast_one]

end BitRace.Replay.Mirror
