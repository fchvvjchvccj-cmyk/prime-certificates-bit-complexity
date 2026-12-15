import LucasSmoothGate

/-! 同链生成的末端保护、固定起点余类、以及无需信任计算脚本的实例。 -/
namespace LucasBlendEnd
open BitRace.Hidden LucasBlend LucasQuart LucasTwoGate

variable {K : Type} [Field K] {z u : K} {i H : ℕ}

theorem honest (two : (2:K) ≠ 0) (three : (3:K) ≠ 0)
    (m : z*u=1) (e : H=6*i) (period : z^(H^4+H^2)=1)
    (hit : z^(H^3*i+H*i)+u^(H^3*i+H*i)=1) :
    let A := D (z+u) (H^3)
    let B := D (z+u) H
    conic (D A i) (D B i)=0 ∧ D A i + D B i + 3 ≠ 0 := by
  dsimp only
  rw [compose,compose,LucasBlend.eval m,LucasBlend.eval m]
  have a : z^(H^3*i)*u^(H^3*i)=1 := by rw [←mul_pow,m,one_pow]
  have b : z^(H*i)*u^(H*i)=1 := by rw [←mul_pow,m,one_pow]
  rw [pow_add,pow_add] at hit
  have eq := terminal a b hit
  refine ⟨eq,safe two three a eq (s:=6*i^2) ?_⟩
  rw [←pow_mul,show H^3*i*(6*(6*i^2)+1)=(H^4+H^2)*(6*i^2) by rw [e];ring,
    pow_mul,period,one_pow]

theorem conic_half (x y : K) :
    (4*x-2*y)^2+3*(2*y)^2-12 = 4*conic (2*x) (2*y) := by
  unfold conic
  ring

theorem powerResidue (j : ℕ) : 36^j % 13 = 36^(j%6) % 13 := by
  conv_lhs => rw [←Nat.mod_add_div j 6, pow_add,pow_mul, Nat.mul_mod,
    Nat.pow_mod (36^6), show 36^6 % 13=1 by decide,one_pow]
  simp

theorem seedResidue (j : ℕ) (h : j%6=2 ∨ j%6=4 ∨ j%6=5) :
    (36^j)^2 + 36^j ≡ (if j%6=5 then 7 else 12) [MOD 13] := by
  unfold Nat.ModEq
  rw [Nat.add_mod, Nat.pow_mod (36^j), powerResidue]
  rcases h with a|a|a <;> rw [a] <;> decide

theorem seedChecks : ∀ n : Fin 13, n.val=6 ∨ n.val=11 →
    n.val^6 % 13 = 12 ∧ n.val^4 % 13 ≠ 1 := by decide +kernel

def step {R : Type} [CommRing R] (x : R) := (x*(x^2-3))^2-2

theorem iter {R : Type} [CommRing R] (t : R) (j : ℕ) :
    step^[j] t = D t (6^j) := by
  induction j with
  | zero => simp [D]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ,←compose]
    generalize D t (6^j)=x
    simp only [step,D]
    ring

def modulus := (6^8)^4+(6^8)^2-1
def start : ZMod modulus := ((19*modulus-1)/13 : ℕ)

theorem exampleSeed : 13*start+1=0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem examplePrime : Nat.Prime modulus := by
  have si : LucasSmooth.Support (6^7) := by
    rw [show (6:ℕ)^7 = 2^7*3^7 by decide]
    exact LucasSmooth.supported 7 7
  have sh : LucasSmooth.Profile modulus (6^7*6) :=
    ⟨by decide,by decide,⟨8,8,by decide⟩,by decide,by decide⟩
  apply LucasSmooth.mixed si sh (step^[24] start) (step^[8] start)
  · rw [←iter,←iter]
    decide +kernel
  · rw [←iter,←iter]
    decide +kernel

end LucasBlendEnd
