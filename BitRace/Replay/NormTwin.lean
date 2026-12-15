import BitRace.Replay.NormOrbit

/-! 一份四次式见证交付两个互素模数。两个分子不同，分母相同。 -/
namespace BitRace.NormOrbit.Twin

variable {n j a b h : ℕ}

def form (a b : ℕ) := b^4+13*a^2*b^2+9*a^4

def left (a b : ℕ) : ℤ := 3*(a:ℤ)^2+(b:ℤ)^2
def right (a b : ℕ) : ℤ := 3*(a:ℤ)^2-(b:ℤ)^2

theorem identities (a b : ℕ) :
    left a b ^ 2 + 7*(↑(a*b:ℕ):ℤ)^2 = form a b ∧
    right a b ^ 2 + 19*(↑(a*b:ℕ):ℤ)^2 = form a b := by
  unfold left right form
  push_cast
  constructor <;> ring

structure Orbit (n h : ℕ) : Prop where
  cop : n.Coprime h
  period : IsPrimitiveRoot (n:ZMod h) (h/2)
  all : ∀ p : ℕ, p.Prime → p ∣ n → ∃ i < h/2, n^i ≡ p [MOD h]

theorem pair (odd : Odd n) (cop : (a*b).Coprime n) (eq : n ∣ form a b)
    (c7 : n.Coprime 7) (c19 : n.Coprime 19)
    (p7 : IsPrimitiveRoot (n:ZMod 7) 3) (p19 : IsPrimitiveRoot (n:ZMod 19) 9) :
    Orbit n 7 ∧ Orbit n 19 := by
  have unit : IsUnit ((↑(a*b:ℕ):ℤ):ZMod n) := by
    rw [Int.cast_natCast];exact (ZMod.isUnit_iff_coprime _ _).mpr cop
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr eq
  obtain ⟨u,v⟩ := identities a b
  have h₇ := congrArg (Int.cast : ℤ → ZMod n) u
  have h₁₉ := congrArg (Int.cast : ℤ → ZMod n) v
  simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,z] at h₇ h₁₉
  refine ⟨⟨c7,p7,?_⟩,⟨c19,p19,?_⟩⟩
  · apply restricts (x:=left a b) (by decide) (by decide) odd c7 unit _ p7
    rw [show disc 7 = -7 by decide,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast,neg_mul]
    exact eq_neg_of_add_eq_zero_left h₇
  · apply restricts (x:=right a b) (by decide) (by decide) odd c19 unit _ p19
    rw [show disc 19 = -19 by decide,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast,neg_mul]
    exact eq_neg_of_add_eq_zero_left h₁₉

def value (j : ℕ) := 1+13*2^j+9*(2^j)^2
def GoodGap (j : ℕ) := j%18=12 ∨ j%18=0

theorem special (hj : GoodGap j) : value j = form (2^(j/2)) 1 := by
  have e : (2^(j/2))^2=2^j := by rw [←pow_mul,show j/2*2=j by unfold GoodGap at hj;omega]
  rw [value,form,show (2^(j/2))^4=((2^(j/2))^2)^2 by ring,e];ring

theorem reduce (h : ℕ) (p : (2:ZMod h)^18=1) :
    (value j:ZMod h)=(value (j%18):ZMod h) := by
  have e : (2:ZMod h)^j=2^(j%18) := by
    conv_lhs => rw [← Nat.mod_add_div j 18,pow_add,pow_mul,p,one_pow,mul_one]
  unfold value
  push_cast
  rw [e]

theorem primitive7 (hj : GoodGap j) : IsPrimitiveRoot (value j:ZMod 7) 3 := by
  rw [reduce 7 (by decide)]
  have u : IsPrimitiveRoot (2:ZMod 7) 3 := by
    rw [IsPrimitiveRoot.iff (by decide)]
    exact ⟨by decide,by intro i lo hi;interval_cases i <;> decide⟩
  rcases hj with e|e
  · rwa [e,show (value 12:ZMod 7)=2 by decide]
  · rwa [e,show (value 0:ZMod 7)=2 by decide]

theorem primitive19 (hj : GoodGap j) : IsPrimitiveRoot (value j:ZMod 19) 9 := by
  rw [reduce 19 (by decide)]
  rcases hj with e|e <;> rw [e,IsPrimitiveRoot.iff (by decide)] <;>
    exact ⟨by decide,by intro i lo hi;interval_cases i <;> decide⟩

theorem coprime (h : ℕ) {k : ℕ} (hk : 0<k) (pr : IsPrimitiveRoot (n:ZMod h) k) :
    n.Coprime h := (ZMod.isUnit_iff_coprime n h).mp (pr.isUnit hk.ne')

theorem result (hj : GoodGap j) (lo : 4≤j) : Orbit (value j) 7 ∧ Orbit (value j) 19 := by
  have odd : Odd (value j) := by
    have ev : 2 ∣ 2^j := dvd_pow_self _ (by omega)
    have a := dvd_mul_of_dvd_right ev 13
    have b := dvd_mul_of_dvd_right (dvd_trans ev (dvd_pow_self _ (by decide : (2:ℕ)≠0))) 9
    rw [Nat.odd_iff,value];omega
  have u := primitive7 hj
  have v := primitive19 hj
  exact pair (a:=2^(j/2)) (b:=1) odd (by rw [mul_one];exact
    (Nat.coprime_two_left.mpr odd).pow_left _) (dvd_of_eq (special hj))
    (coprime _ (by decide) u) (coprime _ (by decide) v) u v

end BitRace.NormOrbit.Twin
