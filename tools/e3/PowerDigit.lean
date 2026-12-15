import tools.e3.BeyondRun

/-! 按项数选定进制。每轮去掉八个低位，记录它们是否全满。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride Early BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def radix (d : ℕ) := (d+2)^8

theorem wide (d : ℕ) : Rad ≤ radix d :=
  Nat.pow_le_pow_left (show 2 ≤ d+2 by omega) 8

theorem positive (d : ℕ) : 0 < radix d := lt_of_lt_of_le (by decide) (wide d)

def possibleGap (d g : ℕ) := ∃ i : ℕ, g+1 = (d+2)^i

theorem digit_law (h : radix d ≤ g) :
    possibleGap d g ↔ g % radix d + 1 = radix d ∧ possibleGap d (g / radix d) := by
  have p := positive d
  have a := Nat.mod_add_div g (radix d)
  constructor
  · rintro ⟨i,e⟩
    have lo : 8 ≤ i := by
      by_contra! lt
      have : (d+2)^i < radix d := Nat.pow_lt_pow_right (by omega) lt
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [pow_add] at e
    change g+1=radix d * (d+2)^j at e
    have de := Nat.dvd_of_mod_eq_zero (show (g+1)%radix d = 0 by rw [e,Nat.mul_mod_right])
    have z := Nat.mod_eq_zero_of_dvd de
    rw [← Nat.mod_add_mod] at z
    have lt := Nat.mod_lt g p
    have full : g % radix d + 1 = radix d := by
      by_contra ne
      rw [Nat.mod_eq_of_lt (by omega : g % radix d + 1 < radix d)] at z
      omega
    refine ⟨full,j,Nat.eq_of_mul_eq_mul_left p ?_⟩
    rw [Nat.mul_add,Nat.mul_one]
    omega
  · rintro ⟨f,j,e⟩
    refine ⟨8+j,?_⟩
    rw [pow_add,← e]
    change g+1=radix d * (g / radix d + 1)
    rw [Nat.mul_add,Nat.mul_one]
    omega

def finalTest (d g : ℕ) := decide (∃ i : Fin 9, g+1=(d+2)^i.val)

theorem final_iff (lo : g < radix d) : finalTest d g = true ↔ possibleGap d g := by
  rw [finalTest,decide_eq_true_eq]
  constructor
  · rintro ⟨i,e⟩; exact ⟨i.val,e⟩
  · rintro ⟨i,e⟩
    have le : i < 9 := by
      by_contra! ge
      have : radix d < (d+2)^i := Nat.pow_lt_pow_right (by omega) (by omega : 8 < i)
      omega
    exact ⟨⟨i,le⟩,e⟩

abbrev Res (d : ℕ) := Fin (radix d)
abbrev Count (d : ℕ) := Res d × Bool
def mark (d g : ℕ) : Count d :=
  (⟨g%radix d,Nat.mod_lt _ (positive d)⟩,decide (radix d ≤ g))

def advanceDigit (s : Count d) (v : Bool) : Count d × Bool :=
  if v then
    let full := decide (s.1.val+1=radix d)
    ((⟨(s.1.val+1)%radix d,Nat.mod_lt _ (positive d)⟩,s.2 || full),full)
  else (s,false)

theorem step (d t : ℕ) (v : Bool) :
    (advanceDigit (mark d t) v).1 = mark d (add t v) ∧
    t/radix d + (advanceDigit (mark d t) v).2.toNat = add t v/radix d := by
  cases v with
  | false => simp [advanceDigit,add]
  | true =>
    have p := positive d
    have l := Nat.mod_lt t p
    simp only [advanceDigit,mark,add,Bool.toNat_true,ite_true,Prod.mk.injEq,Fin.mk.injEq]
    refine ⟨⟨Nat.mod_add_mod ..,Bool.eq_iff_iff.mpr ?_⟩,?_⟩
    · simp only [Bool.or_eq_true,decide_eq_true_eq]
      change radix d ≤ t ∨ decide (t%radix d+1=radix d) = true ↔ decide (radix d ≤ t+1) = true
      rw [decide_eq_true_eq,decide_eq_true_eq]
      by_cases h : t < radix d
      · rw [Nat.mod_eq_of_lt h];omega
      · omega
    · apply Nat.eq_of_mul_eq_mul_left p
      have a := Nat.mod_add_div t (radix d)
      have b := Nat.mod_add_div (t+1) (radix d)
      rw [← Nat.mod_add_mod] at b
      rw [mul_add]
      by_cases h : t%radix d + 1 = radix d
      · rw [h,Nat.mod_self] at b
        simp only [h,decide_true,Bool.toNat_true,mul_one]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : t%radix d + 1 < radix d)] at b
        simp only [h,decide_false,Bool.toNat_false,mul_zero]
        omega

end BitRace.Replay.Composite.ShapeTest.Power
