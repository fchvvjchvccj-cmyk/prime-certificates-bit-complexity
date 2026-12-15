import tools.e3.QuartRoot
import tools.e3.QuartThree
import tools.e3.ForceBill

/-! 把半指数缩放、判三阶和双栈平方的出口连接起来。 -/
namespace BitRace.Replay.Composite.Third
open BitRace.EF.Criterion Sweep LucasSweep
open ForceLoop (cols)
variable {n p x z K N b : ℕ}

theorem passed (hn : Odd n) (co : Nat.Coprime 3 n) (hp : p.Prime) (dv : p ∣ n)
    (eq : (2^(2*K))^N*z ≡ x*x [MOD n]) (ok : z+3 ≡ 0 [MOD n]) : 3 ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have odd := (Nat.coprime_two_left.mpr hn).of_dvd_right dv
  let t : ZMod p := (2^K)^N
  have nz : t ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by
    simpa using ((ZMod.isUnit_iff_coprime 2 p).mpr odd).ne_zero))
  have e := eq.of_dvd dv
  have h := ok.of_dvd dv
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_ofNat] at e
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero] at h
  have a : (x : ZMod p)^2=t^2*z := by
    rw [sq,← e]
    unfold t
    rw [← pow_mul,← pow_mul,← pow_mul]
    ring_nf
  apply Quart.three_field hp (Nat.coprime_two_left.mp odd) (co.of_dvd_right dv) ((x:ZMod p)/t)
  rw [div_pow,a,mul_comm (t^2),mul_div_cancel_right₀ _ (pow_ne_zero _ nz)]
  exact h

def stop (j : Bool) : Cmd (Third.Addr K Bool) := .halt j

theorem rejects (d : Codec (2*K)) (u a b : Bits) (hn : 3 ≤ n) (ho : Odd n)
    (hN : 0 < N) (fit : 4*n ≤ (2^(2*K))^N) (hx : x < 2*n)
    (co : Nat.Coprime 3 n) (hp : p.Prime) (dv : p ∣ n) (bad : ¬ 3 ∣ p-1) :
    Runs (machine d id stop) (enter (start (2*K))) u (stack (ready d N x n) a) b
      (timed (fee (2*K) N) (.halt false)) := by
  apply run d id stop hn ho hN fit hx
  intro y _ e
  rw [decide_eq_false (fun h => bad (passed ho co hp dv e h))]
  exact .halt rfl

def price (b : ℕ) := ForceLoop.load b + fee 16384 (cols b) + 2

theorem accounting (b : ℕ) :
    price b = 2*b+3*ForceLoop.width b+7+(cols b+1)*(196616*cols b+4) := by
  unfold price ForceLoop.load fee LucasSweep.bill cost bits
  ring

theorem fits (big : 131072 ≤ b) : 400*price b ≤ b^2 ∧ price b < CM.V b := by
  have hi : 8*16384*cols b ≤ 9*b+8 := by unfold cols;omega
  have a := Nat.mul_le_mul hi hi
  have g := Nat.mul_le_mul big (le_refl b)
  have h : 400*price b ≤ b^2 := by
    rw [accounting,ForceLoop.width]
    linarith only [hi,a,g,big,Nat.zero_le (cols b)]
  have := CM.V_lower (by omega : 65 ≤ b)
  exact ⟨h,by omega⟩

end BitRace.Replay.Composite.Third
