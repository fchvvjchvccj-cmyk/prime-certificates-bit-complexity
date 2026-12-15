import RaceTurnTargets

/-! 直接与冻结比较。让未落栈和高度总变差共用一份额度。 -/
namespace BitRace.PlusTrace.Turn
open Step Replay Finset

def floorCost (b : ℕ) := 12*windows b^2-allowance b b-b^2/32

theorem overhead {b : ℕ} (hb : 65536≤b) :
    128*allowance b b ≤ 2*b^2 := by
  have hh := Solo.log_control (by omega : 192≤b/128)
  have hl : b.size≤(b/128).size+7 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have := Nat.lt_size_self (b/128)
    omega
  have hm : 128*(12+2*reserve b) ≤ 2*b := by unfold reserve;omega
  have he := Nat.mul_le_mul_left b hm
  unfold allowance
  nlinarith only [he]

theorem strict {b : ℕ} (hb : 65536≤b) : 32*CM.U b < 31*floorCost b := by
  have h₀ : b≤4*windows b+8 := by unfold windows;omega
  have h₁ := Nat.mul_le_mul_left b h₀
  have h₂ := Nat.mul_le_mul_left (4*windows b) h₀
  have h₃ := Nat.mul_le_mul_left b hb
  have h₄ : 4*windows b≤b := by unfold windows;omega
  have he : 12*windows b^2 ≤ floorCost b + allowance b b + b^2/32 := by unfold floorCost;omega
  have hd : b^2/32*32 ≤ b^2 := Nat.div_mul_le_self _ _
  nlinarith only [h₁,h₂,h₃,h₄,he,hd,overhead hb,CM.U_upper b,hb]

variable {p : ℕ} {S : Type} {P : Plan S} {a : Profile p} {c : Choice p} {z : Bits}

theorem lower (W : Target a) (hw : 12*windows p.size^2 ≤ W.total)
    (H : Trace P p a c z) (hg : z ∈ (P.tree p).good) (hr : z ∉ exceptions a c (P.tree p))
    (cheap : H.loss ≤ p.size^2/32) : floorCost p.size ≤ (P.tree p).time z := by
  have he := hw.trans (H.cost W hg hr)
  have hh : allowance p.size a.stop ≤ allowance p.size p.size :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ a.length) _)
      (Nat.mul_le_mul_right _ a.length)
  unfold floorCost;omega

theorem forced (W : Target a) (H : Trace P p a c z)
    (hg : z ∈ (P.tree p).good) (hr : z ∉ exceptions a c (P.tree p))
    (fast : (P.tree p).time z+1 < CM.V p.size) :
    W.total + 1 < CM.U p.size + H.loss + allowance p.size a.stop := by
  have := H.cost W hg hr
  have := CM.V_le_U p.size
  omega

end BitRace.PlusTrace.Turn
