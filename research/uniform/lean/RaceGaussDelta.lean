import RaceGaussLocal

/-! 恶意证书也可用的两类差值，保留二次提升。 -/
namespace BitRace.Gauss
variable {s k n : ℕ} {x y A B L : ℤ}

theorem allCubes (gt : 1<n) (odd : n%2=1) (no : ¬7 ∣ n)
    (a b c : ZMod n) (v : Pass s k (word a b c)) (j : ℕ) (dj : j ∣ n) :
    (j:ℤ)^3 ≡ 1 [ZMOD 2^(s+1)*7^(k+1)] ∨ (j:ℤ)^3 ≡ -1 [ZMOD 2^(s+1)*7^(k+1)] := by
  induction j using Nat.recOnMul with
  | zero => simp at dj;omega
  | one => left;simp
  | prime q h =>
    have u := h.two_le
    have z := malicious h (by by_contra! e;rw [show q=2 by omega] at dj;omega)
      (by intro e;rw [e] at dj;contradiction) dj a b c v
    rcases z with z|z
    · left;symm;rw [Int.modEq_iff_dvd]
      have f := (Int.ofNat_dvd.mpr z)
      rw [Int.natCast_sub (by have := h.pos;exact Nat.one_le_iff_ne_zero.mpr (by positivity))] at f
      push_cast at f;exact f
    · right;symm;rw [Int.modEq_iff_dvd,sub_neg_eq_add]
      exact_mod_cast z
  | mul r w hr hw =>
    rw [Nat.cast_mul,mul_pow]
    rcases hr ((dvd_mul_right ..).trans dj) with h|h <;>
      rcases hw ((dvd_mul_left ..).trans dj) with g|g <;>
      first | left;simpa using h.mul g | right;simpa using h.mul g

theorem factor (h : L ∣ x^3-1) : L ∣ (x-1)*(x^2+x+1) := by
  rw [show (x-1)*(x^2+x+1)=x^3-1 by ring];exact h

theorem cop {p : ℕ} (hp : p.Prime) (h : ¬(p:ℤ) ∣ x) (i : ℕ) :
    IsCoprime ((p:ℤ)^i) x := by
  apply IsCoprime.pow_left
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd]
  simpa using (mt Int.natAbs_dvd_natAbs.mp h)

theorem binary (h : (2:ℤ)^s ∣ x^3-1) : (2:ℤ)^s ∣ x-1 := by
  have ne : ¬(2:ℤ) ∣ x^2+x+1 := by
    by_cases e : x%2=0
    · obtain ⟨r,hr⟩ := Int.dvd_of_emod_eq_zero e
      rw [hr,show (2*r)^2+2*r+1=2*(2*r^2+r)+1 by ring];omega
    · have f : x=2*(x/2)+1 := by omega
      generalize x/2=r at f
      rw [f,show (2*r+1)^2+(2*r+1)+1=2*(2*r^2+3*r+1)+1 by ring];omega
  exact (cop (p:=2) (by decide) ne s).dvd_of_dvd_mul_right (factor h)

theorem seven (h : (7:ℤ)^k ∣ x^3-1) :
    (7:ℤ)^k ∣ x-1 ∨ (7:ℤ)^k ∣ x^2+x+1 := by
  by_cases d : (7:ℤ) ∣ x-1
  · left
    have ne : ¬(7:ℤ) ∣ x^2+x+1 := by
      intro bad
      have u : (7:ℤ) ∣ 3 := by
        rw [show (3:ℤ)=x^2+x+1-(x-1)*(x+2) by ring]
        exact dvd_sub bad (dvd_mul_of_dvd_left d _)
      contradiction
    exact (cop (p:=7) (by decide) ne k).dvd_of_dvd_mul_right (factor h)
  · exact .inr ((cop (p:=7) (by decide) d k).dvd_of_dvd_mul_left (factor h))

theorem lift (hn : L ∣ x*y+1) (h : L ∣ x-1) :
    L ∣ y+1 ∧ L^2 ∣ x*y-1-(y-x) := by
  have hy : L ∣ y+1 := by
    rw [show y+1=x*y+1-(x-1)*y by ring]
    exact dvd_sub hn (dvd_mul_of_dvd_left h _)
  rw [show x*y-1-(y-x)=(x-1)*(y+1) by ring,sq]
  exact ⟨hy,mul_dvd_mul h hy⟩

theorem delta (hn : 2^s*7^k ∣ x*y+1) (h : 2^s*7^k ∣ x^3-1) :
    let a : ℤ := 2^s
    let b : ℤ := 7^k
    (a*b ∣ x-1 ∧ a*b ∣ y+1 ∧ (a*b)^2 ∣ x*y-1-(y-x)) ∨
    (a ∣ x-1 ∧ a ∣ y+1 ∧ a^2 ∣ x*y-1-(y-x) ∧
      b ∣ x^2+x+1 ∧ b ∣ y^2-y+1 ∧ b ∣ y-x-1) := by
  have ha := binary ((dvd_mul_right ..).trans h : (2:ℤ)^s ∣ x^3-1)
  have hb := seven ((dvd_mul_left ..).trans h : (7:ℤ)^k ∣ x^3-1)
  obtain ⟨h₁,h₂⟩ := lift ((dvd_mul_right ..).trans hn) ha
  have w : (7:ℤ)^k ∣ x*y+1 := (dvd_mul_left ..).trans hn
  rcases hb with e|e
  · have cp : IsCoprime ((2:ℤ)^s) (7^k) :=
      (cop (p:=2) (by decide) (x:=7) (by decide) s).pow_right
    have g := cp.mul_dvd ha e
    exact .inl ⟨g,lift hn g⟩
  · have d : (7:ℤ)^k ∣ y-x-1 := by
      rw [show y-x-1=(x^2+x+1)*y-(x*y+1)*(x+1) by ring]
      exact dvd_sub (dvd_mul_of_dvd_left e _) (dvd_mul_of_dvd_left w _)
    right
    refine ⟨ha,h₁,h₂,e,?_,d⟩
    rw [show y^2-y+1=x^2+x+1+(y-x-1)*(y+x) by ring]
    exact dvd_add e (dvd_mul_of_dvd_left d _)

theorem orient (hn : L ∣ x*y+1) (h : x^3 ≡ 1 [ZMOD L] ∨ x^3 ≡ -1 [ZMOD L]) :
    L ∣ x^3-1 ∨ L ∣ y^3-1 := by
  rcases h with h|h
  · exact .inl h.symm.dvd
  right
  have z : x*y ≡ -1 [ZMOD L] := by symm;rw [Int.modEq_iff_dvd,sub_neg_eq_add];exact hn
  have a := z.pow 3
  rw [mul_pow] at a
  have g := (h.mul_right (y^3)).symm.trans a
  have := g.dvd
  rw [show (-1:ℤ)^3- -1*y^3=y^3-1 by ring] at this
  exact this

end BitRace.Gauss
