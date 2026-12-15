import tools.e3.DuoScale

/-! 两个相邻可用系数不能同时产生很大的公因子。 -/
namespace BitRace.Replay.Composite.DuoStop

open BitRace.PlusTrace
variable {n a x p m i t c M b : ℕ}
open DeepHalf LiveReuse BitRace.Marked.MontGuard
variable {q L y r v : ℕ}

def delta (n : ℕ) := 2*radix n%n
def minus (n X : ℕ) := (X+n-delta n)%n
def plus (n X : ℕ) := (X+delta n)%n

def Narrow (n X : ℕ) := (minus n X).gcd n ^ 2 ≤ 2^(n.size/8)*n

theorem gap (hn : 0<n) (hl : 0<L) (cy : y.Coprime n) (u : ℕ) :
    (minus n u).gcd n * (minus n (u+L*y)).gcd n ≤ L*n := by
  let g := (minus n u).gcd n
  let h := (minus n (u+L*y)).gcd n
  let d := g.gcd h
  have dg : d ∣ g := Nat.gcd_dvd_left _ _
  have dh : d ∣ h := Nat.gcd_dvd_right _ _
  have dn : d ∣ n := dg.trans (Nat.gcd_dvd_right _ _)
  have du : d ∣ u+n-delta n :=
    ((Nat.mod_modEq _ _).dvd_iff dn).mp (dg.trans (Nat.gcd_dvd_left _ _))
  have dv : d ∣ u+L*y+n-delta n :=
    ((Nat.mod_modEq _ _).dvd_iff dn).mp (dh.trans (Nat.gcd_dvd_left _ _))
  have := Nat.mod_lt (2*radix n) hn
  rw [show u+L*y+n-delta n = (u+n-delta n)+L*y by unfold delta;omega] at dv
  have dl := (Nat.Coprime.of_dvd_left dn cy.symm).dvd_of_dvd_mul_right ((Nat.dvd_add_right du).mp dv)
  have low : g.lcm h ∣ n := Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  change g*h ≤ L*n
  rw [← Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul (Nat.le_of_dvd hl dl) (Nat.le_of_dvd hn low)

theorem one_narrow (hn : 0<n) (hl : 0<L) (cy : y.Coprime n) (hb : 8*(16*L) ≤ n.size)
    (a : ℕ) : Narrow n (a*y) ∨ Narrow n ((a+L)*y) := by
  rw [add_mul]
  have lo := gap hn hl cy (a*y)
  have le : L ≤ 2^(n.size/8) := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have lim := lo.trans (Nat.mul_le_mul_right n le)
  unfold Narrow
  rcases le_total ((minus n (a*y)).gcd n) ((minus n (a*y+L*y)).gcd n) with h|h
  · left;rw [sq];exact (Nat.mul_le_mul_left _ h).trans lim
  · right;rw [sq];exact (Nat.mul_le_mul_right _ h).trans lim

theorem distinct (hb : 131072 ≤ n.size) (h : Narrow n x) : x ≠ delta n := by
  intro eq
  unfold Narrow at h
  rw [eq,minus,Nat.add_sub_cancel_left,Nat.mod_self,Nat.gcd_zero_left,sq] at h
  have hn := Nat.lt_size.mp (by omega : n.size/8+1 < n.size)
  rw [pow_succ] at hn
  have pos : 0 < 2^(n.size/8) := by positivity
  have := Nat.le_of_mul_le_mul_right h (by omega : 0<n)
  omega

end BitRace.Replay.Composite.DuoStop
