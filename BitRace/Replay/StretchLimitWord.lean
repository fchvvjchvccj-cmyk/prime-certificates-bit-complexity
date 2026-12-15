import BitRace.Replay.StretchExactBill

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door
open Wheel Replay Nineteen Exchange
variable {K J b n : ℕ}

theorem packing (hk : 16384≤K) (hb : 8*K≤b) (hw : J=(b+K+1)/K) :
    9≤J ∧ 7*(K*J)≤8*b := by
  have t := Nat.mul_div_le (b+K+1) K
  rw [←hw] at t
  refine ⟨?_,by omega⟩
  rw [hw,Nat.le_div_iff_mul_le (by omega : 0<K)]
  omega

theorem tariff_strict (hk : 16384≤K) (hb : 8*K≤b) (hw : J=(b+K+1)/K) :
    25*tariff K J < 2*b^2 := by
  obtain ⟨hj,fit⟩ := packing hk hb hw
  have cyc : Mont.cycle K J ≤ 21*K*J := by
    unfold Mont.cycle
    have g := Nat.mul_le_mul_right J (show 20*K+9≤21*K by omega)
    rw [Nat.add_mul (20*K+8) 1,one_mul] at g
    omega
  have top : tariff K J ≤ 988*K*J^2 := by
    have u := Nat.mul_le_mul (show 39*J+71≤47*J by omega) cyc
    have spare : 48≤K*J^2 := le_trans (by omega : 48≤K)
      (Nat.le_mul_of_pos_right K (by positivity))
    unfold tariff
    calc
      _ ≤ K*J^2+(47*J)*(21*K*J) := add_le_add spare u
      _ = _ := by ring
  have m := Nat.mul_le_mul_left K top
  rw [show K*(988*K*J^2)=988*(K*J)^2 by ring] at m
  have z := Nat.pow_le_pow_left fit 2
  rw [mul_pow 7 (K*J),mul_pow 8 b,show (7:ℕ)^2=49 by decide,show (8:ℕ)^2=64 by decide] at z
  have load := Nat.mul_le_mul_right (tariff K J) hk
  have bp : 0<b := by omega
  have nz : 0<b^2 := by positivity
  omega

theorem absolute [NeZero n] (hk : 16384≤K) (hb : 8*K≤n.size) (hw : J=(n.size+K+1)/K) :
    25*Fast.bill K J n<2*n.size^2 :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (upper _ _)) (tariff_strict hk hb hw)

theorem leftover [NeZero n] (hk : 16384≤K) (hb : 8*K≤n.size) (hw : J=(n.size+K+1)/K)
    (t : ℕ) (small : Fast.fails K J n=false → t≤14*n.size^2/25) :
    Quick.cost K J n t ≤ 16*n.size^2/25 := by
  have h := absolute (n:=n) hk hb hw
  unfold Quick.cost Quick.signal
  cases e : Fast.fails K J n <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · have := small e
    omega
  · omega

theorem with_belt [NeZero n] (hk : 16384≤K) (hb : 8*K≤n.size) (hw : J=(n.size+K+1)/K) :
    Quick.clock K J n (4*nineteen K J+n.size^2/400) ≤ 16*n.size^2/25 := by
  apply (Quick.cap_iff hk hb hw _).mpr
  intro _
  have r := Belt.reserve hk hb hw
  have tax := (upper (n:=n) K J).trans (single K J)
  unfold Belt.residual Mux.space
  omega

end BitRace.PowerClass.Stretch.Sparse.Descend.Door
