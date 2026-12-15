import CubicSharp

/-! 多块可重复，整除条件使用全部块的乘积。 -/
namespace BitRace.CubicGate.Actual.Parts

variable {x y a k n F d C p : ℕ}

/-- 分子含公共素因子时仍可逐块扣除。 -/
theorem gcdProduct (x y k : ℕ) :
    Nat.gcd (x*y) k ∣ Nat.gcd x k * Nat.gcd y k := by
  have h : Nat.gcd (x*y) k ∣ x * Nat.gcd y k := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_left _ _))
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd h (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_right _ _))

def rem (x k : ℕ) := x / Nat.gcd x k

theorem restore (x k : ℕ) : Nat.gcd x k * rem x k = x :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left x k)

theorem submul (x y : ℕ) (hk : 0<k) :
    rem x k * rem y k ∣ rem (x*y) k := by
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_right (x*y) hk)
  rw [restore]
  apply dvd_trans (mul_dvd_mul (gcdProduct x y k) (dvd_refl _))
  rw [mul_mul_mul_comm,restore,restore]

structure Part where
  size : ℕ
  bound : ℕ

def mass (L : List Part) := (L.map Part.size).prod
def gain (L : List Part) := (L.map Part.bound).prod
def actualMass (L : List Part) (k : ℕ) := (L.map fun u => rem u.size k).prod

theorem grouped (L : List Part) (hk : 0<k) :
    actualMass L k ∣ rem (mass L) k := by
  induction L with
  | nil => simp [actualMass]
  | cons u us ih =>
    change rem u.size k * actualMass us k ∣ rem (u.size * mass us) k
    exact dvd_trans (Nat.mul_dvd_mul_left _ ih) (submul _ _ hk)

theorem divide (L : List Part) (hk : 0<k) (take : mass L ∣ a*k) :
    actualMass L k ∣ a := by
  apply dvd_trans (grouped L hk)
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_right (mass L) hk)
  rw [restore,Nat.dvd_gcd_mul_iff_dvd_mul,mul_comm k]
  exact take

def Rough (u : Part) := ∀ r : ℕ, r.Prime → r ∣ u.size → u.bound≤r

theorem lower (L : List Part)
    (ok : ∀ u ∈ L, 0<u.size ∧ ¬ u.size ∣ k ∧ Rough u) : gain L ≤ actualMass L k := by
  induction L with
  | nil => simp [gain,actualMass]
  | cons u us ih =>
    obtain ⟨pos,miss,b⟩ := ok u List.mem_cons_self
    have dv : rem u.size k ∣ u.size := ⟨_,(restore _ _).symm.trans (mul_comm _ _)⟩
    have ne : rem u.size k ≠ 1 := by
      intro eq
      have h := restore u.size k
      rw [eq,mul_one] at h
      exact miss (h ▸ Nat.gcd_dvd_right u.size k)
    obtain ⟨r,pr,dr⟩ := Nat.exists_prime_and_dvd ne
    have rp : 0<rem u.size k := Nat.pos_of_dvd_of_pos dv pos
    exact Nat.mul_le_mul ((b r pr (dvd_trans dr dv)).trans (Nat.le_of_dvd rp dr))
      (ih fun v h => ok v (List.mem_cons_of_mem _ h))

def Valid (N d : ℕ) (u : Part) :=
  0<u.size ∧ ¬ d ∣ N/u.size ∧ Rough u

theorem product (L : List Part) (split : phi n=F*C) (fd : F ∣ d)
    (hd : d ∣ phi n) (take : mass L ∣ C) (ok : ∀ u ∈ L, Valid (phi n) d u) :
    F*gain L ≤ d := by
  have pn : 0<phi n := by unfold phi; omega
  have fp : 0<F := Nat.pos_of_mul_pos_right (split ▸ pn : 0<F*C)
  obtain ⟨k,hk⟩ := hd
  have kp : 0<k := Nat.pos_of_mul_pos_left (hk ▸ pn : 0<d*k)
  obtain ⟨a,rfl⟩ := fd
  have ap : 0<a := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_right (hk ▸ pn : 0<F*a*k))
  have eq : C=a*k := by
    apply Nat.eq_of_mul_eq_mul_left fp
    rw [← split,hk,mul_assoc]
  rw [eq] at take
  apply Nat.mul_le_mul_left
  refine le_trans (lower L ?_) (Nat.le_of_dvd ap (divide L kp take))
  intro u h
  obtain ⟨pos,miss,b⟩ := ok u h
  refine ⟨pos,?_,b⟩
  intro dv
  apply miss
  apply Nat.dvd_div_of_mul_dvd
  rw [hk,mul_comm u.size]
  exact Nat.mul_dvd_mul_left _ dv

theorem repeatBlock {R B t : ℕ} (split : phi n=F*C) (fd : F ∣ d) (hd : d ∣ phi n)
    (take : R^t ∣ C) (ok : Valid (phi n) d ⟨R,B⟩) : F*B^t ≤ d := by
  have h := product (List.replicate t (Part.mk R B)) split fd hd
  simp only [mass,gain,List.map_replicate,List.prod_replicate] at h
  apply h take
  intro v hv
  have e := (List.mem_replicate.mp hv).2
  exact e.symm ▸ ok

theorem prime (L : List Part) (split : phi n=F*C) (fd : F ∣ d)
    (hd : d ∣ phi n) (take : mass L ∣ C) (ok : ∀ u ∈ L, Valid (phi n) d u)
    (ns : ∀ t : ℕ, n≠t*t) (wit : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ orbit n d p)
    (cut : phi (n/(stride n*(F*gain L)+1)) < F*gain L) : n.Prime :=
  sharp ns hd wit (product L split fd hd take ok) cut

end BitRace.CubicGate.Actual.Parts
