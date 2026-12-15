import BitRace.Replay.RootJump

/-! The terminal modulus is large enough to recover any possible
integer root, without isolating real roots or scanning a large interval. -/
namespace BitRace.DigitClass.Lifting.Poly3
variable {f : Poly3} {m x : ℤ} {p : Point} {b t n F q y : ℕ}

def modulus (m : ℤ) : ℕ → ℤ
  | 0 => m
  | t+1 => modulus m t ^ 2

def climb (f : Poly3) (m : ℤ) (p : Point) : ℕ → Point
  | 0 => p
  | t+1 => f.jump (modulus m t) (climb f m p t)

theorem Good.climb_all (h : Good f x m p) (root : f.atX x = 0) (t : ℕ) :
    Good f x (modulus m t) (f.climb m p t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.next root

theorem power (m : ℤ) (t : ℕ) : modulus m t = m^(2^t) := by
  induction t with
  | zero => simp [modulus]
  | succ t ih => rw [modulus,ih,← pow_mul,pow_succ]

theorem enough (two : 2 ≤ q) (b : ℕ) : (b:ℤ) < modulus q b.size.size := by
  rw [power,← Nat.cast_pow,Int.ofNat_lt]
  exact (Nat.lt_size_self b).trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.lt_size_self b.size).le).trans (Nat.pow_le_pow_left two _))

def terminal (f : Poly3) (q t : ℕ) (p : Point) :=
  ((f.climb q p t).r % modulus q t).toNat

theorem recover (h : Good f (y:ℤ) (q:ℤ) p) (root : f.atX (y:ℤ) = 0)
    (big : (b:ℤ) < modulus q t) (le : y ≤ b) :
    f.terminal q t p = y := by
  have fit : (y:ℤ) < modulus q t := by omega
  have eq := Int.modEq_iff_dvd.mpr (h.climb_all root t).1
  unfold terminal
  rw [show _ % _ = (y:ℤ) % modulus q t from eq,Int.emod_eq_of_lt (by omega) fit]
  simp

def Try (f : Poly3) (n F b y : ℕ) :=
  0 < y → y ≤ b → (F*y+1)^2 ≤ n → f.atX y = 0 → ¬ (F*y+1) ∣ n

def Sift (f : Poly3) (n F b q t : ℕ) :=
  2 ≤ q ∧ (b:ℤ) < modulus q t ∧
  ∀ r < q, (q:ℤ) ∣ f.atX r →
    ∃ z < q, (q:ℤ) ∣ (z:ℤ)*f.slope r-1 ∧
      f.Try n F b (f.terminal q t ⟨r,z⟩)

theorem start (q y : ℕ) : (q:ℤ) ∣ (y:ℤ) - (↑(y%q):ℤ) := by
  exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _))

theorem Sift.test (s : Sift f n F b q t) (y : ℕ) : f.Try n F b y := by
  intro pos le small root
  have diff := start q y
  have hit : (q:ℤ) ∣ f.atX (y%q:ℕ) := by
    have h := f.change diff
    rw [root,zero_sub,dvd_neg] at h
    exact h
  obtain ⟨z,_,ok,clear⟩ := s.2.2 (y%q) (Nat.mod_lt _ (by have := s.1;omega)) hit
  have h : Good f (y:ℤ) q ⟨(↑(y%q):ℤ),z⟩ := ⟨diff,ok⟩
  rw [recover h root s.2.1 le] at clear
  exact clear pos le small root

theorem clear_prime (hp : n.Prime) (pos : 0 < F) (f : Poly3) (b y : ℕ) :
    f.Try n F b y := by
  intro hy _ sq _ dv
  have := Nat.mul_pos pos hy
  have e := ((Nat.dvd_prime hp).mp dv).resolve_left (by omega)
  rw [e] at sq
  have := hp.one_lt
  nlinarith

end BitRace.DigitClass.Lifting.Poly3
