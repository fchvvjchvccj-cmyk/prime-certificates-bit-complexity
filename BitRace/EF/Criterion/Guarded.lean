import BitRace.EF.Criterion.Overflow

/-! 截断与溢出检测合在同一轮。只要 x、y 和目标各自能放入 n 列即可。 -/

namespace BitRace.EF.Criterion.MulDigit

open Sweep BitRace.Machines

variable {K n i x y z : ℕ}

abbrev GuardState (K : ℕ) := PC (Guard K) (width K)

def endGuard (g : Guard K) : UniformPair.Cmd (GuardState K) :=
  if g.1.mark then .stop (g.1.agree && !excess g)
  else .putB false (.check false (reset g))

def guarded (e : Lane K ≃ Column (width K)) : GuardState K → UniformPair.Cmd (GuardState K) :=
  program (watch e) endGuard

def first (K : ℕ) : GuardState K := .enter false (init K, false, false)

private theorem terminal {g : Guard K}
    (hx : x < (2 ^ K) ^ n) (hz : z < (2 ^ K) ^ n)
    (ha : g.1.agree = true ↔ x % (2 ^ K) ^ n * y % (2 ^ K) ^ n = z % (2 ^ K) ^ n)
    (hc : reset g = guardAt K n x y n) :
    (g.1.agree && !excess g) = decide (x * y = z) := by
  have he : excess g = decide ((2 ^ K) ^ n ≤ x % (2 ^ K) ^ n * y) :=
    congrArg (fun v => v.2.2) hc
  rw [Nat.mod_eq_of_lt hx] at he ha
  rw [Nat.mod_eq_of_lt hz] at ha
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', he, ha, decide_eq_true_eq,
    decide_eq_false_iff_not, not_le]
  exact ⟨fun h => (Nat.mod_eq_of_lt h.2).symm.trans h.1, fun h =>
    ⟨by rw [h, Nat.mod_eq_of_lt hz], by rwa [h]⟩⟩

theorem remaining_guard (e : Lane K ≃ Column (width K)) (u a b : Bits)
    (hx : x < (2 ^ K) ^ n) (hz : z < (2 ^ K) ^ n) (hi : i < n) :
    Trace (guarded e) (decide (x * y = z)) (.enter false (guardAt K n x y i))
      u (stack (frame e n x y z i) a) b ((n - i) * cost (width K) n + 1) 0 := by
  induction h : n - i using Nat.strong_induction_on generalizing i with
  | ind r ih =>
    let data := frame e n x y z i
    let v := walk (watch e) (guardAt K n x y i) data
    obtain ⟨hd, hm, ha, hc⟩ := backup e x y z hi
    have hv : v.2 = frame e n x y z (i + 1) := hd
    have hreset : reset v.1 = guardAt K n x y (i + 1) := hc
    have hr : Trace (guarded e) (decide (x * y = z)) (.done v.1) u (stack v.2 a) b
        ((n - (i + 1)) * cost (width K) n + 1) 0 := by
      by_cases he : i + 1 = n
      · have hm' : v.1.1.mark = true := hm.mpr he
        rw [he] at ha hreset
        have hf : (v.1.1.agree && !excess v.1) = decide (x * y = z) := terminal hx hz ha hreset
        rw [he, Nat.sub_self, Nat.zero_mul]
        exact .stop (by simp only [guarded, program, duplex, endGuard, hm', ite_true, hf])
      · have hm' : v.1.1.mark = false := Bool.eq_false_iff.mpr (fun ht => he (hm.mp ht))
        have hs := ih (n - (i + 1)) (by omega) (i := i + 1) (by omega) rfl
        rw [hv]
        exact same_instruction (by simp [guarded, program, duplex, endGuard, push, hm', hreset]) hs
    have hh := roundtrip (f := watch e) (exit := endGuard) (q := guardAt K n x y i) data hr
    have hlen : data.length = n := length_rows _ _ _ _ _ _ _
    rw [hlen, show (n - (i + 1)) * cost (width K) n + 1 + cost (width K) n =
        r * cost (width K) n + 1 by
      rw [show r = n - (i + 1) + 1 by omega, Nat.add_mul]
      omega] at hh
    exact hh

theorem checked_full (e : Lane K ≃ Column (width K)) (u a b : Bits)
    (hn : 0 < n) (hx : x < (2 ^ K) ^ n) (hy : y < (2 ^ K) ^ n) (hz : z < (2 ^ K) ^ n) :
    Trace (guarded e) (decide (x * y = z)) (first K)
      u (stack (rows e n x y z 0 1) a) b (steps K n) 0 := by
  have hp : 0 < (2 ^ K) ^ n := by positivity
  simpa [frame, steps, first, guardAt, Nat.mod_one, hy.not_ge, hp.not_ge] using
    remaining_guard (y := y) e u a b hx hz hn

theorem compiled_guard (K : ℕ) (e : Lane K ≃ Column (width K)) :
    ∃ (k : ℕ) (P : Code k) (pc : Fin (k + 1)), ∀ (n : ℕ), 0 < n →
      ∀ (x y z : ℕ), x < (2 ^ K) ^ n → y < (2 ^ K) ^ n → z < (2 ^ K) ^ n →
      ∀ (u a b o : Bits) (s : ℕ),
        BitRace.loop P false s pc u [] (stack (rows e n x y z 0 1) a) b o =
          if steps K n ≤ s then some (decide (x * y = z), o.reverse) else none := by
  obtain ⟨k, addr, _⟩ := addresses (GuardState K)
  refine ⟨k, UniformPair.compile addr (guarded e) (first K) false,
    addr (UniformPair.active (first K)), ?_⟩
  intro n hn x y z hx hy hz u a b o s
  simpa only [Nat.add_zero] using
    (checked_full e u a b hn hx hy hz).simulation addr (first K) false o s

end BitRace.EF.Criterion.MulDigit
