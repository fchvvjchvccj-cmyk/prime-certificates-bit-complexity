import BitRace.Replay.Composite.OddWord

/-! 固定参数的平方检查。在开方之前不取选择位，不需要分解 n−1。 -/
namespace BitRace.Replay.Composite.SquareTest

open Radix

structure Test where
  c : ℕ
  d : ℕ
  pos : 0 < c

def target (P : Test) (n : ℕ) := P.c*n+P.d^2
def limit (P : Test) := P.c+2*P.d
def yes (P : Test) (n : ℕ) :=
  decide (limit P < n) && decide (rest .root 1 (target P n) = 0)

variable {P : Test} {n a k p : ℕ}

theorem criterion :
    yes P n = true ↔ limit P < n ∧ ∃ t : ℕ, target P n = t^2 := by
  rw [yes,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  apply and_congr_right
  intro _
  simp only [rest]
  constructor
  · intro h
    have : (target P n).sqrt^2 ≤ target P n := by rw [sq]; exact Nat.sqrt_le _
    exact ⟨_,le_antisymm (Nat.sub_eq_zero_iff_le.mp h) this⟩
  · rintro ⟨t,ht⟩
    rw [ht,Nat.sqrt_eq']
    omega

theorem split (h : yes P n = true) :
    ∃ t : ℕ, P.d < t ∧ t+P.d < n ∧ (t+P.d)*(t-P.d) = P.c*n := by
  obtain ⟨t,he⟩ := (criterion.mp h).2
  have hl := (criterion.mp h).1
  unfold target at he
  unfold limit at hl
  have hp := P.pos
  have ht : P.d < t := by nlinarith [Nat.mul_pos hp (show 0 < n by omega)]
  have hn : t+P.d < n := by
    by_contra! hu
    nlinarith [Nat.mul_lt_mul_of_pos_right hl (show 0 < n by omega),
      Nat.mul_le_mul_left P.d hu,Nat.mul_le_mul_left n hu,Nat.mul_le_mul_left t hu]
  refine ⟨t,ht,hn,?_⟩
  rw [Nat.mul_sub]
  have : (t+P.d)*t = P.c*n+(t+P.d)*P.d := by nlinarith
  omega

theorem sound (h : yes P n = true) : ¬ n.Prime := by
  obtain ⟨t,ht,hl,he⟩ := split h
  intro hp
  have hd : n ∣ (t+P.d)*(t-P.d) := he.symm ▸ dvd_mul_left n P.c
  rcases hp.dvd_mul.mp hd with h'|h' <;> have := Nat.le_of_dvd (by omega) h' <;> omega

def square : Test := ⟨1,0,by decide⟩
def family (x : ℕ) : Test := ⟨x+1,1,by omega⟩

theorem squares (ha : 1 < a) : yes square (a^2) = true := by
  apply criterion.mpr
  exact ⟨by simp [limit,square]; nlinarith, a,by simp [target,square]⟩

theorem rep (ha : 1 < a) (hk : 0 < k) (hp : 3 ≤ p) :
    yes (family (a^(2*k)-2)) (Spaced.rep (a^(2*k)) p) = true := by
  let x := a^(2*k)
  have hx : 1 < x := one_lt_pow₀ ha (by omega : 2*k ≠ 0)
  have ht : x+1 < Spaced.rep x p := by
    have h := Nat.pow_le_pow_right (by omega : 0 < x) (show 2 ≤ p-1 by omega)
    exact (show x+1 < x^2 by nlinarith).trans_le (h.trans (Spaced.bounds hx (by omega : 1 ≤ p)).1)
  apply criterion.mpr
  constructor
  · change x-2+1+2*1 < Spaced.rep x p
    omega
  · refine ⟨a^(k*p),?_⟩
    change (x-2+1)*Spaced.rep x p+1^2 = _
    rw [show x-2+1=x-1 by omega,one_pow,Spaced.geom hx]
    unfold x
    rw [← pow_mul,← pow_mul]
    congr 1
    ring

def suite : List Test := [square, family 6559, family 254, family 1679614]

def caught (xs : List Test) (n : ℕ) := xs.any fun P => yes P n

theorem safe {xs : List Test} (hp : n.Prime) : caught xs n = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨_,_,hh⟩ := List.any_eq_true.mp h
  exact sound hh hp

theorem three (hp : 3 ≤ p) : caught suite (Spaced.rep 6561 p) := by
  exact List.any_eq_true.mpr ⟨family 6559,by simp [suite],
    rep (by decide : 1 < 3) (by decide : 0 < 4) hp⟩

theorem six (hp : 3 ≤ p) : caught suite (Spaced.six p) := by
  exact List.any_eq_true.mpr ⟨family 1679614,by simp [suite],
    rep (by decide : 1 < 6) (by decide : 0 < 4) hp⟩

theorem two (hp : 3 ≤ p) : caught suite (Spaced.rep 256 p) := by
  exact List.any_eq_true.mpr ⟨family 254,by simp [suite],
    rep (by decide : 1 < 2) (by decide : 0 < 4) hp⟩

end BitRace.Replay.Composite.SquareTest
