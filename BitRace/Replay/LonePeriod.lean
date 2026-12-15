import BitRace.Replay.LoneWord

/-! 模数在一个二幂周期附近时，蒙哥马利缩放可以在同余式中抵消。所有短标记字均越过前筛。 -/

namespace BitRace.Focus.Isolate
open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Marked.MontGuard
variable {K n x y A B X R k w l b : ℕ} {z v : Bits}

variable {t h m j : ℕ}

theorem impossible (odd : Odd x) (large : 1<x) : x*2^k ≠ 2^l := by
  intro eq
  have dvd : x ∣ 2^l := ⟨_,eq.symm⟩
  have cop := (Nat.coprime_two_right.mpr odd).pow_right l
  exact large.ne (cop.eq_one_of_dvd dvd).symm

theorem short_period (rel : 2^t ≡ 1 [MOD n]) (gap : b≤t) (dist : t≤b+h)
    (up : b ≤ m) (dn : m≤b+h) (small : 14*(w+h+1)<n.size)
    (odd : Odd X) (large : 1<X) (fit : X<2^w) : ¬ Exposed n (2^m) X := by
  intro bad
  have lift : 2^m*2^(t-b) ≡ 2^(m-b) [MOD n] := by
    rw [←pow_add,show m+(t-b)=t+(m-b) by omega,pow_add]
    simpa only [one_mul] using rel.mul_right (2^(m-b))
  have g : (X*2^(t-b))^12*X ≡ (2^(m-b))^12*X [MOD n] := by
    apply Nat.ModEq.trans _ ((lift.pow 12).mul_right X)
    rw [mul_pow,mul_pow (2^m)]
    rw [mul_right_comm (X^12),mul_right_comm ((2^m)^12)]
    exact bad.mul_right _
  have a : X*2^(t-b) < 2^(w+h+1) := by
    apply (Nat.mul_lt_mul_of_pos_right fit (by positivity : 0<2^(t-b))).trans_le
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have y : 2^(m-b)<2^(w+h+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have z := fit.trans_le (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (show w ≤ 2*(w+h+1) by omega))
  exact impossible odd large (literal small a y (by omega) z g)

theorem period (form : (2^h-1)*n+1=2^t) (hh : 0<h) :
    2^t ≡ 1 [MOD n] ∧ n.size ≤ t ∧ t ≤ n.size+h := by
  have e : 1 < 2^h := one_lt_pow₀ (by decide) hh.ne'
  have l := Nat.le_mul_of_pos_left n (by omega : 0<2^h-1)
  have u := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self n) (by omega : 0<2^h-1)
  have s := Nat.mul_le_mul_right (2^n.size) (Nat.sub_le (2^h) 1)
  refine ⟨?_,Nat.size_le.mpr (by omega),?_⟩
  · exact ((Nat.modEq_iff_dvd' (by omega : 1≤2^t)).mpr
      (by rw [←form,Nat.add_sub_cancel];exact dvd_mul_left _ _)).symm
  · apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
    rw [add_comm n.size,pow_add];omega

theorem every (hk : 16384 ≤ K) (hb : 20*K ≤ n.size) (large : 20*h ≤ n.size)
    (hh : 0<h) (ho : Odd n) (form : (2^h-1)*n+1=2^t)
    (len : z.length=Sample.width 3 n.size) :
    Frame.reject K n (Marked.base z) = false := by
  let m := K*limbs n.size K
  obtain ⟨a,g,d⟩ := period form hh
  have dm : m ≤ n.size+K+1 := Nat.mul_div_le _ _
  have gm : n.size+2 ≤ m := (Marked.MontGuard.layout hk (by omega : 8*K ≤ n.size)).2.1
  let H := max h (K+1)
  have fit := room (by omega : 131072≤n.size)
  have bound := (Marked.interval z).2
  rw [len] at bound
  have odd : Odd (Marked.base z) := ⟨4*OrderSample.base z+1, by unfold Marked.base; ring⟩
  have big : 1<Marked.base z := by unfold Marked.base;omega
  apply Bool.eq_false_iff.mpr
  intro bad
  have fail := exposed ho bad
  rw [←pow_mul] at fail
  exact short_period (h:=H) a g (by unfold H;omega) (m:=m) (by omega)
    (by unfold H;omega) (by unfold H;omega) odd big bound fail

end BitRace.Focus.Isolate
