import tools.e3.PowerFamily

/-! 后端费用要给五次模乘及加载留出空间。下界只向实际执行指定数量全宽往返的排程收费。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride Early BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open Focus EF.Criterion.MulDigit EF.Criterion.Mont Ternary
variable {K M m : ℕ} {Q : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {ext : Mont.Ext K}
    {D : Scout e ext M Q} {T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S}
    {hk : 16384 ≤ K} {hm : 8*K ≤ M}
    {P : OddPlan (Ternary.Front (Coin.Place K M Q S))}

open BitRace.Marked.MontGuard

def fullTrip (K b : ℕ) := (20*K+8)*limbs b K+4

theorem rent_floor (K b j : ℕ) :
    13*b + (5*limbs b K+6)*fullTrip K b ≤ Coin.allowance K b j := by
  unfold Coin.allowance Coin.base Focus.Engine.pack Ternary.label fullTrip
  dsimp only
  rw [total_eq]
  omega

theorem width_floor (hk : 16384 ≤ K) (hb : 8*K ≤ b) : 20*b ≤ fullTrip K b := by
  have lo := (layout hk hb).2.1
  unfold fullTrip
  nlinarith

theorem reserve (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    100*b^2+133*K*b ≤ K*Coin.allowance K b j := by
  have lo := (layout hk hb).2.1
  apply le_trans _ (Nat.mul_le_mul_left _ (rent_floor K b j))
  have bound := Nat.mul_le_mul_left (K*(5*limbs b K+6)) (width_floor hk hb)
  have scaled := Nat.mul_le_mul_right b lo
  linarith only [bound,scaled,Nat.zero_le b]

theorem backend_cap (hk : 16384 ≤ K) (hb : 8*K ≤ b)
    (limit : Coin.allowance K b j + n < CM.V b) :
    3*K*n + 300*b^2 + 375*K*b < 2*K*b^2 := by
  have up := CM.U_upper b
  have lim := limit.trans_le (CM.V_le_U _)
  have h := Nat.mul_lt_mul_of_pos_left lim (by omega : 0 < K)
  linarith only [h,Nat.mul_le_mul_left K up,reserve (j:=j) hk hb]

theorem trips (hk : 16384 ≤ K) (hb : 8*K ≤ b)
    (limit : Coin.allowance K b j + n < CM.V b)
    (spent : r * fullTrip K b ≤ n) :
    30*(r+5*limbs b K+6) < b := by
  by_contra! high
  have a := Nat.mul_le_mul_right b high
  have w := Nat.mul_le_mul_left (r+5*limbs b K+6) (width_floor hk hb)
  have lim := limit.trans_le (CM.V_le_U _)
  linarith only [a,w,lim,spent,rent_floor K b j,CM.U_upper b,Nat.zero_le b]

theorem overrun (install : Ternary.Aligned (Coin.backend D T hk hm) P)
    (hard : Hard M m b) (wheel : D.kill (ones b)=false)
    (c : Bool) (spent : r*fullTrip K b ≤ T.steps (ones b) [c])
    (many : b ≤ 30*(r+5*limbs b K+6)) :
    ∀ tail, CM.V b ≤ (P.plan.tree (ones b)).time (c::tail)+1 := by
  have hb := hard.big
  rw [size_ones] at hb
  intro tail
  rw [(actual install hard.big wheel hard.clear).2 c tail]
  exact le_of_not_gt fun lt => many.not_gt (trips hk (hm.trans hb) lt spent)

theorem universal_limit (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hard : Hard M m b) (wheel : D.kill (ones b)=false)
    (fallback : Coin.Fallback D T) (c : Bool) :
    3*K*T.steps (ones b) [c] + 300*b^2 + 375*K*b < 2*K*b^2 := by
  have hb := hard.big
  rw [size_ones] at hb
  exact backend_cap hk (hm.trans hb) (requires_both hard wheel fallback c)

end BitRace.Replay.Composite.ShapeTest.Power
