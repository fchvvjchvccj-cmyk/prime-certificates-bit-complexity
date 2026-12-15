import BitRace.OrbitRace

/-! Transform a polynomial in the signed factor digit into one in
the positive variable p-1. This reuses the existing lift unchanged. -/
namespace BitRace.Centred
open DigitClass.Lifting
variable {n F p : ℕ} {u x : ℤ} {f : Poly3}

def transform (f : Poly3) (F : ℕ) (u : ℤ) : Poly3 :=
  let t := u-1
  let a := f.a
  let b := f.b*F
  let c := f.c*(F:ℤ)^2
  let d := f.d*(F:ℤ)^3
  ⟨a*u^3,(3*a*t+b)*u^2,(3*a*t^2+2*b*t+c)*u,a*t^3+b*t^2+c*t+d⟩

theorem transformed (f : Poly3) (F : ℕ) {y : ℤ} (e : u*y+(u-1)=F*x) :
    (transform f F u).atX y = (F:ℤ)^3*f.atX x := by
  have eq : (transform f F u).atX y =
      f.a*(u*y+(u-1))^3 + f.b*(F:ℤ)*(u*y+(u-1))^2 +
      f.c*(F:ℤ)^2*(u*y+(u-1)) + f.d*(F:ℤ)^3 := by
    simp only [transform,Poly3.atX]
    ring
  rw [eq,e,Poly3.atX]
  ring

theorem regular (reg : f.Regular) (pos : 0 < F) (nonzero : u ≠ 0) :
    (transform f F u).Regular := by
  by_cases a : f.a = 0
  · right
    have b := reg.resolve_left (not_not.mpr a)
    simp [transform,a,b,nonzero,pos.ne']
  · left
    exact mul_ne_zero a (pow_ne_zero _ nonzero)

def Filter (n F : ℕ) (f : Poly3) :=
  (transform f F 1).strip.Fast n 1 n.sqrt ∧
    (transform f F (-1)).strip.Fast n 1 n.sqrt

theorem Filter.block (ok : Filter n F f) (reg : f.Regular) (pos : 0 < F)
    (pr : p.Prime) (dv : p ∣ n) (low : p^2 ≤ n)
    (eq : |1+(F:ℤ)*x| = p) (zero : f.atX x = 0) : False := by
  obtain ⟨s,sign,e⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ s*p = 1+(F:ℤ)*x := by
    rcases le_total 0 (1+(F:ℤ)*x) with a|a
    · rw [abs_of_nonneg a] at eq;exact ⟨1,Or.inl rfl,by omega⟩
    · rw [abs_of_nonpos a] at eq;exact ⟨-1,Or.inr rfl,by omega⟩
  have ppos := pr.one_lt
  have len : p-1 ≤ n.sqrt := (Nat.sub_le p 1).trans
    (Nat.le_sqrt.mpr (by simpa only [pow_two] using low))
  have fast : (transform f F s).strip.Fast n 1 n.sqrt := by
    rcases sign with rfl|rfl
    · exact ok.1
    · exact ok.2
  have e' : s*(((p-1:ℕ):ℤ))+(s-1)=(F:ℤ)*x := by
    rw [Nat.cast_sub ppos.le,Nat.cast_one]
    linear_combination e
  have root := transformed f F e'
  rw [zero,mul_zero] at root
  apply discard fast (regular reg pos (by omega : s ≠ 0)) (by omega) len root
  · rwa [one_mul,Nat.sub_add_cancel ppos.le]
  · rwa [one_mul,Nat.sub_add_cancel ppos.le]

theorem pass (prime : n.Prime) (F : ℕ) (f : Poly3) : Filter n F f :=
  ⟨Poly3.fast_prime prime (by decide) _ _,Poly3.fast_prime prime (by decide) _ _⟩

end BitRace.Centred
