import BitRace.Replay.Mirror
import BitRace.EF.Criterion.SingleDyadic

/-! 第二位决定二幂出现在哪一侧。同一计数器同时适用于前驱、后继。
    非命中输入保留确定性的单模数回退。 -/

namespace BitRace.Replay.Mirror

open EF.Criterion PlusTrace.Route

variable {n e u : ℕ}

def streak (d : Bool) : Bits → ℕ
  | [] => 0
  | a::xs => if a = d then streak d xs + 1 else 0

def span : Bits → ℕ
  | [] => 0
  | [_] => 1
  | _::d::xs => streak d xs + 2

def long (x : Bits) := decide (x.length ≤ 3*span x)

theorem streak_ones (x : Bits) : streak true x = ones x := by
  induction x with
  | nil => rfl
  | cons d xs ih => cases d <;> simp [streak,ones,ih]

theorem odd_part (hn : 0 < n) : ∃ u, Odd u ∧ n = 2^(streak false n.bits)*u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with h|h
    · obtain ⟨m,hm⟩ := h
      obtain ⟨u,hu,he⟩ := ih m (by omega) (by omega)
      have hb : n.bits = false :: m.bits := by
        rw [show n = Nat.bit false m by rw [Nat.bit_val];simp;omega,
          Nat.bits_append_bit m false (by omega)]
      exact ⟨u,hu,by rw [hb,streak,ite_eq_left rfl,pow_succ',mul_assoc,← he];omega⟩
    · obtain ⟨m,hm⟩ := h
      have hb : n.bits = true :: m.bits := by
        rw [show n = Nat.bit true m by rw [Nat.bit_val];simp;omega,
          Nat.bits_append_bit m true (by simp)]
      exact ⟨n,⟨m,hm⟩,by simp [hb,streak]⟩

theorem minus_split (hn : 2 < n) (h4 : n%4 = 1) :
    2 ≤ span n.bits ∧ ∃ u, Odd u ∧ n = 2^(span n.bits)*u+1 := by
  let m := n/4
  have pos : 0 < m := by unfold m;omega
  have hb : n.bits = true :: false :: m.bits := by
    have h : n = Nat.bit true (Nat.bit false m) := by simp [Nat.bit_val,m];omega
    rw [h,Nat.bits_append_bit _ true (by simp),Nat.bits_append_bit _ false (by omega)]
  obtain ⟨u,hu,he⟩ := odd_part pos
  rw [hb,span]
  refine ⟨by omega,u,hu,?_⟩
  rw [pow_add,mul_comm (2^streak false m.bits),mul_assoc,← he]
  unfold m
  omega

theorem plus_split (h4 : n%4 = 3) : span n.bits = ones n.bits := by
  let m := n/4
  have hb : n.bits = true :: true :: m.bits := by
    have h : n = Nat.bit true (Nat.bit true m) := by simp [Nat.bit_val,m];omega
    rw [h,Nat.bits_append_bit _ true (by simp),Nat.bits_append_bit _ true (by simp)]
  rw [hb,span,streak_ones,ones,ones]

theorem minus_iff (hn : 2 < n) (h4 : n%4 = 1) (use : long n.bits = true)
    {a : ℕ} (hc : choose n = some a) :
    branch n a (2^(span n.bits)) ((n-1)/2^(span n.bits)) = true ↔ n.Prime := by
  obtain ⟨he,u,_,eq⟩ := minus_split hn h4
  have div : (n-1)/2^(span n.bits) = u := by
    rw [show n-1 = 2^(span n.bits)*u by omega,Nat.mul_div_cancel_left _ (by positivity)]
  have cube : n < (2^(span n.bits))^3 := by
    rw [long,decide_eq_true_eq,Nat.size_eq_bits_len] at use
    rw [← pow_mul,mul_comm (span n.bits)]
    exact Nat.size_le.mp use
  rw [div]
  obtain ⟨r,hr⟩ : ∃ r, span n.bits = r+1 := ⟨span n.bits-1,by omega⟩
  rw [hr] at eq cube ⊢
  exact exact_branch hn eq cube (choose_neg h4 hc)

/-- 参数和商均由输入恢复，不从选择带获得。 -/
def select (n : ℕ) (use : Bool) : Bool :=
  if n.size < 4 then decide (n=2 ∨ n=3 ∨ n=5 ∨ n=7)
  else if n%2 = 0 then false
  else if use then
    if n%4 = 3 then
      let e := span n.bits
      PlusTrace.Route.branch n (e-2) ((n+1)/2^e)
    else match choose n with
      | some a => branch n a (2^(span n.bits)) ((n-1)/2^(span n.bits))
      | none => Single.Select.hybrid n
  else Single.Select.hybrid n

def both (n : ℕ) := select n (long n.bits)

theorem both_iff (n : ℕ) : both n = true ↔ n.Prime := by
  rw [both,select]
  split
  next hb =>
    have hn : n < 8 := Nat.size_le.mp (by omega : n.size ≤ 3)
    interval_cases n <;> decide
  next hb =>
    have hn : 8 ≤ n := Nat.lt_size.mp (by omega : 3 < n.size)
    split
    next h2 =>
      have hc : ¬ n.Prime := fun hp => by
        have := hp.eq_two_or_odd
        omega
      simp [hc]
    next h2 =>
      split
      next use =>
        split
        next h4 =>
          have eq := plus_split h4
          have hg : usePlus n.bits = true := by simpa [usePlus,long,eq] using use
          obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := split_input (by omega) hg
          rw [eq]
          exact PlusTrace.Route.exact_branch h₁ h₂ h₃ h₄ h₅
        next h4 =>
          split
          next a hc => exact minus_iff (by omega) (by omega) use hc
          next => exact Single.Select.hybrid_iff _
      next => exact Single.Select.hybrid_iff _

theorem both_eq (n : ℕ) : both n = decideAll n :=
  Bool.eq_iff_iff.mpr ((both_iff n).trans (all_iff n).symm)

end BitRace.Replay.Mirror
