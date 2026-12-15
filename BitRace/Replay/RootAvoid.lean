import BitRace.Replay.RootClimb

/-! The discriminant detects a repeated root. A repeated cubic
needs at most two integer quotients, including the triple-root case. -/
namespace BitRace.DigitClass.Lifting.Poly3
variable {f : Poly3} {x : ℤ} {q : ℕ}

def Regular (f : Poly3) := f.a ≠ 0 ∨ f.b ≠ 0

def disc (f : Poly3) :=
  18*f.a*f.b*f.c*f.d - 4*f.b^3*f.d + f.b^2*f.c^2 -
    4*f.a*f.c^3 - 27*f.a^2*f.d^2

def alpha (f : Poly3) := f.b^2 - 3*f.a*f.c
def beta (f : Poly3) := f.b*f.c - 9*f.a*f.d
def other (f : Poly3) (x : ℤ) := f.b^2-4*f.a*f.c-2*f.a*f.b*x-3*f.a^2*x^2

theorem identity (f : Poly3) (x : ℤ) :
    f.disc = (f.slope x)^2*f.other x +
      f.atX x * (18*f.a*(f.b+3*f.a*x)*(f.slope x) -
      4*(f.b+3*f.a*x)^3 - 27*f.a^2*f.atX x) := by
  unfold disc slope atX other
  ring

theorem divides (h : (q:ℤ) ∣ f.atX x) (g : (q:ℤ) ∣ f.slope x) :
    (q:ℤ) ∣ f.disc := by
  rw [identity f x]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_pow g (by decide : 2 ≠ 0)) _)
    (dvd_mul_of_dvd_left h _)

theorem triple (det : f.disc = 0) (root : f.atX x = 0) (zero : f.alpha = 0) :
    3*f.a*x+f.b = 0 := by
  have e := identity f x
  rw [det,root,zero_mul,add_zero] at e
  have h : (3*f.a*x+f.b)^2 = 0 := by
    rcases mul_eq_zero.mp e.symm with l|r
    · have eq : f.slope x = 0 := sq_eq_zero_iff.mp l
      rw [show (3*f.a*x+f.b)^2 = f.alpha + 3*f.a*f.slope x by unfold alpha slope;ring,
        zero,eq,mul_zero,zero_add]
    · rw [show (3*f.a*x+f.b)^2 = 4*f.alpha - 3*f.other x by unfold alpha other;ring,
        zero,r,mul_zero,mul_zero,sub_zero]
  exact sq_eq_zero_iff.mp h

theorem repeated (det : f.disc = 0) (root : f.atX x = 0) :
    2*f.alpha*x+f.beta = 0 ∨ f.a*f.alpha*x + (f.b*f.alpha-f.a*f.beta) = 0 := by
  have e := identity f x
  rw [det,root,zero_mul,add_zero] at e
  rcases mul_eq_zero.mp e.symm with l|r
  · left
    have z : f.slope x = 0 := sq_eq_zero_iff.mp l
    have eq : 2*f.alpha*x+f.beta =
        (3*f.a*x+f.b)*f.slope x-9*f.a*f.atX x := by unfold alpha beta slope atX;ring
    rw [eq,root,z,mul_zero,mul_zero,sub_zero]
  · right
    have eq : f.a*f.alpha*x + (f.b*f.alpha-f.a*f.beta) =
        (3*f.a*x+f.b)*f.other x+9*f.a^2*f.atX x := by unfold alpha beta other atX;ring
    rw [eq,r,root,mul_zero,mul_zero,zero_add]

end BitRace.DigitClass.Lifting.Poly3


/-! A small prime avoiding a nonzero discriminant exists without
a distributional assumption. Use the project's dyadic prime count. -/
namespace BitRace.DigitClass.Lifting.Poly3
open Finset EF.Criterion
variable {f : Poly3} {k n q F b : ℕ} {d : ℤ}

def bits (d : ℤ) := max 32 (d.natAbs.size.size+4)

theorem avoid (hn : 0 < n) (large : 32 ≤ k) (enough : 16*n.size < 2^k) :
    ∃ q : ℕ, q.Prime ∧ q.size = k ∧ ¬ q ∣ n := by
  by_contra! all
  let S := primesAt k
  have sub : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨pr,sz⟩ := mem_primesAt.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,all _ pr sz,hn.ne'⟩
  have dv : (∏ p ∈ S, p) ∣ n := (prod_dvd_prod_of_subset _ _ (fun i => i) sub).trans
    (Nat.prod_primeFactors_dvd n)
  have low : (2^(k-1))^S.card ≤ n := by
    refine le_trans ?_ (Nat.le_of_dvd hn dv)
    rw [← prod_const]
    exact prod_le_prod fun i hi => Nat.lt_size.mp
      (by have := (mem_primesAt.mp hi).2;omega)
  rw [← pow_mul] at low
  have small := Nat.lt_size.mpr low
  have count : 2^k < 6*k*S.card := primesAt_many large
  have x : k ≤ 2*(k-1) := by omega
  have := Nat.mul_le_mul_right S.card x
  nlinarith

theorem prime_modulus (h : d ≠ 0) :
    ∃ q : ℕ, q.Prime ∧ q.size = bits d ∧ ¬ (q:ℤ) ∣ d := by
  have k : 16*d.natAbs.size < 2^bits d := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show d.natAbs.size.size+4 ≤ bits d from le_max_right _ _))
    rw [pow_add,mul_comm]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by decide)
  obtain ⟨p,pr,sz,nd⟩ := avoid (Int.natAbs_pos.mpr h) (le_max_left _ _) k
  exact ⟨p,pr,sz,by rwa [Int.natCast_dvd]⟩

theorem inverse (hp : q.Prime) (clean : ¬ (q:ℤ) ∣ f.disc) (r : ℕ)
    (hit : (q:ℤ) ∣ f.atX r) :
    ∃ z < q, (q:ℤ) ∣ (z:ℤ)*f.slope r-1 := by
  let : Fact q.Prime := ⟨hp⟩
  have alive : (f.slope r : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => clean (divides hit h)
  let z := (f.slope r : ZMod q)⁻¹
  refine ⟨z.val,ZMod.val_lt _,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_zmod_val,Int.cast_one,sub_eq_zero]
  exact inv_mul_cancel₀ alive

theorem simple (prime : n.Prime) (fp : 0 < F) (ordinary : f.disc ≠ 0) (b : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q.size = bits f.disc ∧ f.Sift n F b q b.size.size := by
  obtain ⟨p,hp,size,nd⟩ := prime_modulus ordinary
  refine ⟨p,hp,size,hp.two_le,enough hp.two_le b,?_⟩
  intro r _ hit
  obtain ⟨z,hz,eq⟩ := inverse hp nd r hit
  exact ⟨z,hz,eq,clear_prime prime fp _ _ _⟩

end BitRace.DigitClass.Lifting.Poly3
