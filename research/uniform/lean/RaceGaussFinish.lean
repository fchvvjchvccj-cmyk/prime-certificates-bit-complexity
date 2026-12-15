import RaceGaussDelta

/-! 有限区间内排除平方即可判素。使用严格的平凡分解边界。 -/
namespace BitRace.Gauss
variable {n s k : ℕ} {x y h : ℤ}

def Clear (n A B h : ℤ) :=
  ∀ d : ℤ, -(n-1)<d → d<n-1 →
    (((A*B)^2 ∣ n-1-d ∧ -(A*B-1)*d≤n ∧ (A*B+1)*d≤n) ∨
     (A^2 ∣ n-1-d ∧ B ∣ d-1 ∧ -h*d≤n ∧ h*d≤n)) →
    ∀ r : ℤ, d^2+4*n≠r^2

theorem small (hx : 1<x) (hy : 1<y) (hnz : 0≤h)
    (hh : h≤2^s-1 ∨ h^2≤7^k) (hn : 2^s*7^k ∣ x*y+1)
    (hc : 2^s*7^k ∣ x^3-1) (test : Clear (x*y) (2^s) (7^k) h) : False := by
  have xp : 0<x := by omega
  have yp : 0<y := by omega
  apply test (y-x) (by nlinarith) (by nlinarith) _ (x+y) (by ring)
  rcases delta hn hc with ⟨l,r,u⟩|⟨l,r,u,a,b,c⟩
  · have m := Int.le_of_dvd (by omega) l
    have w := Int.le_of_dvd (by omega) r
    left;refine ⟨u,?_,?_⟩
    · by_cases z : 0≤y-x
      · have f : (1:ℤ)≤2^s*7^k := by
          have v : (0:ℤ)<2^s*7^k := by positivity
          omega
        nlinarith
      · nlinarith
    · by_cases z : 0≤y-x
      · nlinarith
      · have f : (0:ℤ)<2^s*7^k := by positivity
        nlinarith
  · have m := Int.le_of_dvd (by omega) l
    have w := Int.le_of_dvd (by omega) r
    have f := Int.le_of_dvd (by nlinarith) a
    have g := Int.le_of_dvd (by nlinarith) b
    have l₁ : h≤x := by rcases hh with e|e <;> by_contra! bad <;> nlinarith
    have l₂ : h≤y := by rcases hh with e|e <;> by_contra! bad <;> nlinarith
    right
    exact ⟨u,c,by nlinarith,by nlinarith⟩

theorem sound (gt : 1<n) (odd : n%2=1) (no : ¬7 ∣ n) (hn : 2^(s+1)*7^(k+1) ∣ n+1)
    (a b c : ZMod n) (v : Pass s k (word a b c))
    (pos : 0≤h) (hh : h≤2^(s+1)-1 ∨ h^2≤7^(k+1))
    (test : Clear n (2^(s+1)) (7^(k+1)) h) : n.Prime := by
  by_contra bad
  obtain ⟨x,d,hx,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt gt).mp bad
  have f := allCubes gt odd no a b c v x d
  obtain ⟨y,e⟩ := d
  have hy : 1<y := by by_contra! z;interval_cases y <;> simp_all
  have i : (n:ℤ)=x*(y:ℤ) := by exact_mod_cast e
  rw [i] at test
  have w := Int.ofNat_dvd.mpr hn
  push_cast at w
  rw [i] at w
  rcases orient w f with g|g
  · exact small (by omega) (by omega) pos hh w g test
  · rw [mul_comm (x:ℤ)] at w test
    exact small (by omega) (by omega) pos hh w g test

theorem mask {n d t : ℤ} (miss : ∀ j : ZMod t.natAbs,
    (d:ZMod t.natAbs)^2+4*(n:ZMod t.natAbs)≠j^2) (r : ℤ) :
    d^2+4*n≠r^2 := by
  intro e
  apply miss r
  exact_mod_cast congrArg (fun x : ℤ => (x:ZMod t.natAbs)) e

end BitRace.Gauss
