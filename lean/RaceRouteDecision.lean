import RaceRouteClock
import RacePrefixShortcut
import BitRace.EF.Criterion.SingleDecision

/-! 低位读入顺序与 n+1 的二幂分解完全一致。
    适用范围内只需一次确定性迹测试，范围外保留已有单模数判据。 -/

namespace BitRace.PlusTrace.Route

open Prefix EF.Criterion

variable {n e u : ℕ}

theorem factor (n : ℕ) : ∃ u, Odd u ∧ n+1 = 2^(ones n.bits)*u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n;exact ⟨1,odd_one,rfl⟩
    rcases Nat.even_or_odd n with h|h
    · obtain ⟨m,hm⟩ := h
      have hbit : n = Nat.bit false m := by rw [Nat.bit_val];simp;omega
      have hbits : n.bits = false::m.bits := by
        rw [hbit,Nat.bits_append_bit _ _ (by omega)]
      exact ⟨n+1,⟨m,by omega⟩,by simp [hbits,ones]⟩
    · obtain ⟨m,hm⟩ := h
      obtain ⟨u,hu,he⟩ := ih m (by omega)
      have hbit : n = Nat.bit true m := by rw [Nat.bit_val];simp;omega
      have hbits : n.bits = true::m.bits := by rw [hbit,Nat.bits_append_bit _ _ (by simp)]
      exact ⟨u,hu,by rw [hbits,ones,pow_succ',mul_assoc,← he];omega⟩

theorem shape (hn : n+1=2^e*u) (hu : Odd u) (he : 2 ≤ e) :
    n.size ≤ 3*e ↔ u < (2^e)^2 := by
  have hpow : 2^(3*e) = 2^e*(2^e)^2 := by rw [mul_comm 3,pow_mul];ring
  rw [Nat.size_le,hpow]
  constructor
  · intro h
    have hle : u ≤ (2^e)^2 := Nat.le_of_mul_le_mul_left
      (by rw [← hn];omega) (by positivity : 0 < (2:ℕ)^e)
    refine lt_of_le_of_ne hle ?_
    intro hh
    apply hu.not_two_dvd_nat
    rw [hh,← pow_mul]
    exact dvd_pow_self _ (by omega)
  · intro h
    exact lt_trans (by omega : n < 2^e*u) (Nat.mul_lt_mul_of_pos_left h (by positivity))

theorem split_input (hb : 4 ≤ n.size) (h : usePlus n.bits = true) :
    let s := ones n.bits-2
    let u := (n+1)/2^(ones n.bits)
    n+1 = 2^(s+2)*u ∧ Odd n ∧ Odd u ∧ u < (2^(s+2))^2 ∧ n%4=3 := by
  rw [usePlus,decide_eq_true_eq,Nat.size_eq_bits_len] at h
  have he : 2 ≤ ones n.bits := by omega
  obtain ⟨d,ho,hd⟩ := factor n
  have hh : (n+1)/2^(ones n.bits) = d := by rw [hd,Nat.mul_div_cancel_left _ (by positivity)]
  have h₄ : n%4=3 := by
    have hdiv : 4 ∣ n+1 := by
      rw [hd]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) he) d
    omega
  dsimp only
  rw [hh,Nat.sub_add_cancel he]
  exact ⟨hd,Nat.odd_iff.mpr (by omega),ho,(shape hd ho he).mp h,h₄⟩

/-- 先做判别式。命中即拒绝，只有未命中才找参数。 -/
def branch (n s u : ℕ) : Bool :=
  if h : 0 < n then
    letI : NeZero n := ⟨h.ne'⟩
    if n%24 = 15 then false else if hit n (2^(s+2)) u then false else
      let a := seed (pick n).1
      decide (tail (pair (a : ZMod n) u).1 s = 0)
  else false

theorem exact_branch {s : ℕ} (hn : n+1 = 2^(s+2)*u) (ho : Odd n) (hu : Odd u)
    (hc : u < (2^(s+2))^2) (h4 : n%4=3) :
    branch n s u = true ↔ n.Prime := by
  by_cases h15 : n%24 = 15
  · have h₁ : 0 < n := by omega
    simp [branch,h₁,h15,composite15 h15]
  have he : branch n s u = true ↔ test n (seed (pick n).1) s u = true := by
    have h₁ : 0 < n := by omega
    simp only [branch,test,dite_eq_left h₁,ite_eq_right h15,Bool.and_eq_true,decide_eq_true_eq,hn,
      Nat.odd_iff.mp ho,Nat.odd_iff.mp hu,hc,and_self,true_and,Bool.not_eq_true']
    cases hit n (2^(s+2)) u <;> simp
  rw [he]
  exact ⟨sound,fun hp => prime_win hp hn ho hu hc (pick_good hp h4)⟩

def answer (n : ℕ) (flag : Bool) : Bool :=
  if n.size < 4 then decide (n=2 ∨ n=3 ∨ n=5 ∨ n=7)
  else if flag then
    let e := ones n.bits
    branch n (e-2) ((n+1)/2^e)
  else Single.decidePrime n

def decideAll (n : ℕ) := answer n (usePlus n.bits)

theorem all_iff (n : ℕ) : decideAll n = true ↔ n.Prime := by
  unfold decideAll answer
  split
  next hb =>
    have hn : n < 8 := Nat.size_le.mp (by omega : n.size ≤ 3)
    interval_cases n <;> decide
  next hb =>
    split
    next h =>
      obtain ⟨hn,ho,hu,hc,h4⟩ := split_input (by omega) h
      exact exact_branch hn ho hu hc h4
    next => exact Single.decidePrime_iff _

end BitRace.PlusTrace.Route
