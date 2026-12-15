import BitRace.Replay.TowerRun
import BitRace.Replay.LogPrice

/-! 按各层真实乘数位宽求和。包括越界层、复位和写出递推次数。 -/

namespace BitRace.Tower
open EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Frame.Factor.Half

variable {K N x y z t i m c s L : ℕ} {e : Lane K ≃ Column (width K)}

variable {b : ℕ}

def rounds (K c x : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 => digits K x + 1 + rounds K c (grow c x) s

theorem exact_bill (K N c x s : ℕ) :
    bill K N c x s = rounds K c x s * cost (width K) N + s := by
  induction s generalizing x with
  | zero => simp [bill,rounds]
  | succ s ih =>
    rw [rounds,bill,price,ih]
    ring

theorem gain (hx : 2≤x) (c : ℕ) : 2*x.size ≤ (grow c x).size+1 := by
  have p := Nat.size_pos.mpr (show 0<x by omega)
  have le := Nat.lt_size.mp (show x.size-1<x.size by omega)
  have h : 2^((x.size-1)*2) ≤ grow c x := by
    rw [pow_mul,sq]
    exact Nat.mul_le_mul le (le.trans (Nat.le_add_right _ _))
  have := Nat.lt_size.mpr h
  omega

theorem amortized (hk : 0<K) (hx : 2≤x) (pos : 0<s)
    (cross : FirstCross c x z s) (cap : z.size ≤ b) :
    K*rounds K c x s + x.size ≤ 2*b+(2*K+1)*s := by
  induction s generalizing x with
  | zero => omega
  | succ s ih =>
    have lt : x<z := cross.prior 0 (by omega)
    have up := (Nat.size_le_size lt.le).trans cap
    have row : K*digits K x < x.size+K :=
      (columns_bounds hk (Nat.size_pos.mpr (by omega : 0<x))).2.2
    rw [rounds,mul_add,mul_add,mul_one]
    cases s with
    | zero => rw [rounds,mul_zero,zero_add,mul_one];omega
    | succ s =>
      have next : FirstCross c (grow c x) z (s+1) := by
        refine ⟨fun i hi => ?_,?_⟩
        · rw [← advance];exact cross.prior _ (by omega)
        · rw [← advance];exact cross.endAt
      have g := ih (hx.trans (rises hx c).le) (by omega) next
      have h := gain hx c
      rw [Nat.mul_succ (2*K+1) (s+1)]
      omega

def rooms (b : ℕ) := 2*(b/16384+1)

theorem room_bounds (b : ℕ) : 2*b+1 ≤ 16384*rooms b ∧ 16384*rooms b ≤ 2*b+32768 := by
  unfold rooms
  omega

theorem fits (hb : 131072 ≤ b) (cap : z.size ≤ b) (hc : c ≤ 4) :
    grow c z < (2^16384)^rooms b := by
  have hz := Nat.size_le.mp cap
  have g : 4 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤b)
  have hi : z+c < 2^(b+1) := by rw [pow_succ];omega
  have h := Nat.mul_lt_mul_of_lt_of_lt hz hi
  rw [← pow_add,show b+(b+1)=2*b+1 by omega] at h
  rw [← pow_mul]
  exact h.trans_le (Nat.pow_le_pow_right (by decide)
    (room_bounds b).1)

theorem budget (hb : 131072 ≤ b) (hx : 2≤x) (pos : 0<s)
    (cross : FirstCross c x z s) (cap : z.size ≤ b) :
    50 * bill 16384 (rooms b) c x s ≤ b^2 := by
  have ss := (stop_bound hx cross).trans (Nat.size_le_size cap)
  obtain ⟨lo,hi⟩ := Focus.Sample.logarithm hb
  have a : 6000*s ≤ b := by
    have q := Nat.pow_le_pow_left lo 2
    nlinarith only [Nat.mul_le_mul_right b.size q,hi,ss,Nat.zero_le b.size]
  have r := amortized (by decide : 0<16384) hx pos cross cap
  have m : 16384 * rounds 16384 c x s ≤ 8*b := by omega
  have t : cost (width 16384) (rooms b) ≤ 37*b := by
    have p := (room_bounds b).2
    unfold cost width rooms
    omega
  rw [exact_bill]
  have h := Nat.mul_le_mul m t
  nlinarith only [h,a,hb,Nat.mul_le_mul_left b hb]

end BitRace.Tower
