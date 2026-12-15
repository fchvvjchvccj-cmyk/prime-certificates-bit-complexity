import tools.e3.ShapeRough

/-! 间距在模 256 下伪装成三的幂。强测试通过，逐字节等距筛也会放行。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep

variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

theorem camo (k : ℕ) : allow .first (gap k-1) 2 := by
  have e : 3^(61+(k+2)) ≡ gap k [MOD Rad] := by
    rw [pow_add,gap]
    exact (show 3^61 ≡ 19 [MOD Rad] by decide).mul_right _
  have hi := (room k).2
  have pos : 0 < (3:ℕ)^(61+(k+2)) := by positivity
  have tagEq : (tag (gap k-1)).1 = (tag (3^(61+(k+2))-1)).1 := by
    apply Fin.ext
    change (gap k-1)%Rad = (3^(61+(k+2))-1)%Rad
    unfold Nat.ModEq Rad at *
    omega
  change orbit (tag 2) _ = true
  rw [tagEq]
  exact orbit_ok (by decide) (by decide) (Nat.sub_add_cancel pos)

theorem raw_triple (k : ℕ) : triple k = raw [gap k-1,gap k-1] := by
  have eq := rep_eq (gap k-1) 2
  rw [Nat.sub_add_cancel (by have := room k;omega : 1 ≤ gap k)] at eq
  exact eq.symm

theorem escapes_test (k : ℕ) : ¬ hit (triple k) := by
  rw [raw_triple,exact_iff,goal,closed,expand]
  rintro (⟨_,_,bad⟩|⟨_,bad⟩)
  · have := room k
    simp [origin,greater] at bad
    omega
  · exact bad (camo k)

theorem visits (k : ℕ) (hi : Rad ≤ gap k-1) : quick (triple k) = none := by
  rw [raw_triple]
  let gs := [gap k-1,gap k-1]
  have slow : early (summary (raw gs)) = none := (slow_iff _ _).mpr (by simp [hi])
  change select (summary (raw gs)) = none
  rw [select,slow]
  have f : forced (summary (raw gs)) ≠ true := by
    rw [summary_raw,forced,Ne,Bool.and_eq_true]
    exact fun u => (by decide : 2 ≠ 1) (single.mp (eq_of_beq u.1))
  simp [f]

open DuoStop.Growing
theorem scaled_words {w : ℕ} (hw : 2 ≤ w) (hr : r < 8) (hs : s.Coprime n)
    (huge : 1024^12 < n) (clean : ∀ d : ℕ, 0 < d → d ≤ 1024 → d.Coprime n) :
    ∃ i < 2^w,
      let X := Interval.raw w r i
      X%64/8=r ∧ X.Coprime (n) ∧ (X*s).Coprime (n) ∧
        ¬ (X*s)^12 ≡ 1 [MOD n] := by
  obtain ⟨c,y,lo,hi,unit,build⟩ := Interval.candidates hw hr (clean _ (by decide) (by omega))
  have existsGood : ∃ d, (d=c ∨ d=c+64) ∧ ¬ (d*y*s)^12 ≡ 1 [MOD n] := by
    by_contra! all
    have e := (all c (.inl rfl)).trans (all (c+64) (.inr rfl)).symm
    rw [mul_assoc,mul_assoc (c+64),mul_pow c,mul_pow (c+64)] at e
    have can := Nat.ModEq.cancel_right_of_coprime
      ((unit.mul_left hs).pow_left 12).symm.gcd_eq_one e
    have up := (Nat.pow_le_pow_left hi 12).trans_lt huge
    have low := Nat.pow_lt_pow_left (by omega : c < c+64) (by decide : 12 ≠ 0)
    exact low.ne (can.eq_of_lt_of_lt (low.trans up) up)
  obtain ⟨d,hd,no⟩ := existsGood
  obtain ⟨i,lt,e⟩ := build d hd
  have cp := (clean _ (by omega : 0 < d) (by omega)).mul_left unit
  refine ⟨i,lt,?_,e.symm ▸ cp,?_,?_⟩
  · unfold Interval.raw;omega
  · rw [e];exact cp.mul_left hs
  · rw [e];exact no

theorem words {w : ℕ} (hw : 2 ≤ w) (hr : r < 8) (hs : s.Coprime (triple k))
    (wide : 1024 ≤ 3^(k+3)) :
    ∃ i < 2^w,
      let X := Interval.raw w r i
      X%64/8=r ∧ X.Coprime (triple k) ∧ (X*s).Coprime (triple k) ∧
        ¬ (X*s)^12 ≡ 1 [MOD triple k] := by
  have huge : 1024^12 < triple k := by
    have lt := Nat.lt_size.mp (by rw [triple_size];have := room k;omega : 121 < (triple k).size)
    exact lt_of_lt_of_le (by decide) lt
  exact scaled_words hw hr hs huge (fun d hd h => avoids k hd (h.trans wide))

end BitRace.Replay.Composite.ShapeTest
