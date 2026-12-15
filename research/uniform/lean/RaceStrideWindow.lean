import RaceStrideRaw

/-! 给任意宽度的总幂端点提供可执行的递推式，末块可截短。 -/
namespace BitRace.PlusTrace.Turn.Stride

variable {R : Type} [CommRing R]

def stepPow (a x : R) (w c : ℕ) := x^(2^w)*a^c

theorem transition (p i w : ℕ) (hi : i+w+1≤p.size) (a : R) :
    stepPow a (a^front p i) w (front p (i+w)%2^w)=a^front p (i+w) := by
  have h : front p i=front p (i+w)/2^w := by
    unfold front
    rw [Nat.div_div_eq_div_mul,←pow_add,show p.size-1-(i+w)+w=p.size-1-i by omega]
  rw [stepPow,←pow_mul,←pow_add,h,mul_comm, Nat.div_add_mod]

def advance (p : ℕ) (a : R) (w : ℕ) : ℕ → R
  | 0 => a
  | k+1 => stepPow a (advance p a w k) w (front p (w*(k+1))%2^w)

theorem endpoints {p w k : ℕ} (hb : (p-1).size=p.size) (hl : w*k+1≤p.size) (a : R) :
    advance p a w k=a^front p (w*k) := by
  induction k with
  | zero =>
    have he : front p 0=1 := by
      have hx := Nat.lt_size.mp (show p.size-1<(p-1).size by omega)
      have hy := Nat.lt_size_self (p-1)
      rw [hb,show p.size=p.size-1+1 by omega,pow_succ] at hy
      unfold front
      rw [Nat.sub_zero]
      exact Nat.div_eq_of_lt_le (by simpa using hx) (by rw [mul_comm];exact hy)
    simp [advance,he]
  | succ k ih =>
    rw [Nat.mul_succ] at hl
    rw [advance,ih (by omega),Nat.mul_succ,transition _ _ _ hl]

def finish (p w : ℕ) (a : R) :=
  let k := (p.size-1)/w
  let d := p.size-1-w*k
  stepPow a (advance p a w k) d ((p-1)%2^d)

theorem fullPower {p : ℕ} [Fact p.Prime] (hb : 36≤p.size) (w : ℕ) (a : R) :
    finish p w a=a^(p-1) := by
  let k := (p.size-1)/w
  have hl : w*k≤p.size-1 := Nat.mul_div_le _ _
  have hh := transition p (w*k) (p.size-1-w*k) (by omega) a
  rw [Nat.add_sub_of_le hl,show front p (p.size-1)=p-1 by simp [front]] at hh
  unfold finish
  dsimp only
  rw [endpoints (bits hb) (by change w*k+1≤p.size;omega)]
  exact hh

end BitRace.PlusTrace.Turn.Stride
