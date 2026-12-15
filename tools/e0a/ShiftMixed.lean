import ShiftClean
namespace BitRace.Shift
open Plus
set_option maxHeartbeats 3000000

theorem pathTwo {x y : ℕ} (p : Path 3 2 x y) :
    (x%1344=0 ∧ y%1344=2) ∨ (x%1344=2 ∧ y%1344=6) ∨
    (x%1344=6 ∧ y%1344=16) ∨ (x%1344=16 ∧ y%1344=42) ∨
    (x%1344=42 ∧ y%1344=110) ∨ (x%1344=110 ∧ y%1344=288) ∨
    (x%1344=288 ∧ y%1344=754) ∨ (x%1344=754 ∧ y%1344=630) ∨
    (x%1344=630 ∧ y%1344=1136) ∨ (x%1344=1136 ∧ y%1344=90) ∨
    (x%1344=90 ∧ y%1344=478) ∨ (x%1344=478 ∧ y%1344=0) ∨
    (x%1344=0 ∧ y%1344=866) ∨ (x%1344=866 ∧ y%1344=1254) ∨
    (x%1344=1254 ∧ y%1344=208) ∨ (x%1344=208 ∧ y%1344=714) ∨
    (x%1344=714 ∧ y%1344=590) ∨ (x%1344=590 ∧ y%1344=1056) ∨
    (x%1344=1056 ∧ y%1344=1234) ∨ (x%1344=1234 ∧ y%1344=1302) ∨
    (x%1344=1302 ∧ y%1344=1328) ∨ (x%1344=1328 ∧ y%1344=1338) ∨
    (x%1344=1338 ∧ y%1344=1342) ∨ (x%1344=1342 ∧ y%1344=0) := by
  induction p with
  | base => decide
  | next _ h ih =>
    rcases ih with t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t
    · iterate 1 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 2 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 3 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 4 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 5 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 6 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 7 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 8 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 9 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 10 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 11 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 12 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 13 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 14 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 15 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 16 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 17 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 18 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 19 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 20 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 21 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 22 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 23 right

      exact ⟨t.2,by omega⟩
    · left
      exact ⟨t.2,by omega⟩

theorem pathThree {x y : ℕ} (p : Path 8 3 x y) :
    (x%496=0 ∧ y%496=3) ∨ (x%496=3 ∧ y%496=24) ∨
    (x%496=24 ∧ y%496=189) ∨ (x%496=189 ∧ y%496=0) ∨
    (x%496=0 ∧ y%496=307) ∨ (x%496=307 ∧ y%496=472) ∨
    (x%496=472 ∧ y%496=493) ∨ (x%496=493 ∧ y%496=0) := by
  induction p with
  | base => decide
  | next _ h ih =>
    rcases ih with t|t|t|t|t|t|t|t
    · iterate 1 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 2 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 3 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 4 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 5 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 6 right
      left
      exact ⟨t.2,by omega⟩
    · iterate 7 right

      exact ⟨t.2,by omega⟩
    · left
      exact ⟨t.2,by omega⟩

theorem clean (m r : ℕ) : Clean (2^(2*m+4)*3^(r+1)) := by
  intro a k d _ l e dd p
  have avoid (v : ℕ) (c : Nat.Coprime v 2) (b : Nat.Coprime v 3) (u : 1 < v) :
      ¬v ∣ 2^(2*m+4)*3^(r+1) := by
    intro t
    have w := Nat.dvd_gcd (dvd_refl v) t
    rw [((c.pow_right _).mul_right (b.pow_right _)).gcd_eq_one] at w
    have := Nat.eq_one_of_dvd_one w
    omega
  have h : 48 ∣ 2^(2*m+4)*3^(r+1) := by
    rw [pow_add 2,pow_succ 3]
    exact ⟨2^(2*m)*3^r,by ring⟩
  rcases small p rfl e l dd with t|t
  · subst d
    rw [show k=3 by omega] at p
    have ne := avoid 7 (by decide) (by decide) (by decide)
    have w : ¬32 ∣ 2^(2*m+4)*3^(r+1) ∨ 64 ∣ 2^(2*m+4)*3^(r+1) := by
      by_cases i : m=0
      · subst m
        left
        have c : Nat.Coprime 32 (3^(r+1)) := Nat.Coprime.pow_right _ (by decide)
        exact fun h => (by have := c.dvd_of_dvd_mul_right h;norm_num at this)
      right
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 6≤2*m+4 by omega)) _
    have z := pathTwo p
    rcases z with t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t <;> omega
  subst d
  rw [show k=8 by omega] at p
  have ne := avoid 31 (by decide) (by decide) (by decide)
  have z := pathThree p
  omega

theorem mixed {n H m r t j : ℕ} (s : n+H^2=H^4+1)
    (hm : H=2^(2*m+4)*3^(2*r+1)) (ht : t=2^(m+2)*3^r)
    (endpt : j=1 ∨ j=7 ∨ j=13 ∨ j=19)
    (x : ZMod n) (hit : x^(2^(2*m+1)*3^(2*r))=(Ray.root (t:ZMod n) H)^j) : n.Prime := by
  apply terminal s _ _ _ _ _ x hit
  · rw [hm,ht,mul_pow,←pow_mul,←pow_mul,mul_comm (m+2),mul_comm r,show 2*(m+2)=2*m+4 by omega,
      pow_succ 3 (2*r)]
    ring
  · rw [ht];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  · rw [hm,show 2*m+4=2*m+1+3 by omega,pow_add 2 _ 3,pow_succ 3]
    ring
  · rw [hm];exact clean _ _
  · rcases endpt with rfl|rfl|rfl|rfl <;> decide

end BitRace.Shift
