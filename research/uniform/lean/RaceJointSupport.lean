import RaceJointGate

/-! 在包含重素因子的输入上，非零的高次幂保证原值在某个素因子上非零。
    只需对输入位长取上整对数次平方。 -/
namespace BitRace.OrbitEnd.Joint

variable {n k d : ℕ}

theorem vanishes (pos : 0<n) (small : n<2^k)
    (all : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ d) : n ∣ d^k := by
  induction k generalizing n with
  | zero => simp at small;omega
  | succ k ih =>
    by_cases h : n=1
    · simp [h]
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd h
    have a := all p hp dv
    obtain ⟨m,rfl⟩ := dv
    have hm := Nat.pos_of_mul_pos_left pos
    have le := Nat.mul_le_mul_right m hp.two_le
    rw [pow_succ] at small
    rw [pow_succ',Nat.mul_comm d (d^k),Nat.mul_comm p]
    exact Nat.mul_dvd_mul (ih hm (by omega)
      (fun q hq e => all q hq (dvd_mul_of_dvd_right e p))) a

theorem support (pos : 0<n) (small : n<2^k) (z : ZMod n) (ne : z^k≠0) :
    ∃ p : ℕ, p.Prime ∧ ∃ dv : p ∣ n, ZMod.castHom dv (ZMod p) z ≠ 0 := by
  let : NeZero n := ⟨pos.ne'⟩
  by_contra! bad
  apply ne
  rw [←ZMod.natCast_zmod_val z,←Nat.cast_pow,ZMod.natCast_eq_zero_iff]
  refine vanishes pos small ?_
  intro p hp dv
  have e := bad p hp dv
  rw [←ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff] at e
  exact e

def squares {R : Type} [CommRing R] (z : R) : ℕ → R
  | 0 => z
  | i+1 => (squares z i)^2

theorem squaresEq {R : Type} [CommRing R] (z : R) (i : ℕ) : squares z i=z^(2^i) := by
  induction i with
  | zero => simp [squares]
  | succ i ih => rw [squares,ih,←pow_mul,←pow_succ]

def depth (n : ℕ) := (n.size-1).size

theorem survives (pos : 0<n) (z : ZMod n) (ne : squares z (depth n)≠0) :
    ∃ p : ℕ, p.Prime ∧ ∃ dv : p ∣ n, ZMod.castHom dv (ZMod p) z ≠ 0 := by
  rw [squaresEq] at ne
  apply support pos _ _ ne
  apply Nat.size_le.mp
  have h := Nat.lt_size_self (n.size-1)
  unfold depth
  omega

end BitRace.OrbitEnd.Joint
