import BitRace.Replay.RootStrip
import BitRace.EF.RootWidth

/-! Recover the exact three integer polynomials from the digits.
All candidate roots, even those outside the permitted interval,
are subject to the original strict divisor checks. -/
namespace BitRace.DigitClass.Lifting
open Polynomial
variable {F n D E s B x : ℕ} {t w : ℤ} {f : Poly3}

def quadratic (D E : ℕ) : Poly3 := ⟨0,1,-(D:ℤ),E⟩

def cubic (F D E s : ℕ) (t w : ℤ) : Poly3 :=
  let z := (shift F E s:ℤ) - w
  ⟨F*s,-(F:ℤ)*t,F*z-t+s*D,z-s*E⟩

theorem quadratic_eval (D E x : ℕ) :
    (quadratic D E).atX x = (quad D E).eval (x:ℤ) := by
  simp only [quadratic,Poly3.atX,quad,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  ring

theorem cubic_eval (F D E s : ℕ) (t w : ℤ) (x : ℕ) :
    (cubic F D E s t w).atX x = (cube F D E s t w).eval (x:ℤ) := by
  simp only [cubic,Poly3.atX,cube,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  ring

theorem regular (fp : 0 < F) (sp : 0 < s) (D E : ℕ) (t w : ℤ) :
    (cubic F D E s t w).Regular :=
  Or.inl (show (F:ℤ)*s ≠ 0 by positivity)

theorem discard (pass : f.strip.Fast n F B) (reg : f.Regular)
    (xp : 0 < x) (le : x ≤ B) (root : f.atX x = 0)
    (dv : (F*x+1) ∣ n) (sq : (F*x+1)^2 ≤ n) : False :=
  pass.passes.test (Poly3.intact reg).2 x xp le sq ((Poly3.same reg _).mpr root) dv

def Test (n F D E B : ℕ) :=
  let u := obtainPair F D (2*B)
  Form n F D E ∧ Room F E B ∧
  (quadratic D E).strip.Fast n F D ∧
  (cubic F D E u.1 u.2 0).strip.Fast n F B ∧
  (cubic F D E u.1 u.2 F).strip.Fast n F B

theorem Test.prime (h : Test n F D E B) (two : 2 ≤ n)
    (localDiv : ShortSeeds.Fourth.Common n F) : n.Prime := by
  obtain ⟨fm,room,q,a,b⟩ := h
  have fp : 0 < F := by have := fm.2;omega
  have pair := computes fm.2 (show 0 < 2*B by have := room.1;omega)
  by_contra bad
  obtain ⟨x,y,k,rep,dv,low⟩ := factors two fm localDiv bad
  rcases cases_three rep room pair with ⟨le,root⟩|⟨le,root⟩
  · exact discard q (Or.inr one_ne_zero) rep.xpos le
      ((quadratic_eval _ _ _).trans root) dv low
  rcases root with hit|hit
  · exact discard a (regular fp pair.1 _ _ _ _) rep.xpos le.le
      ((cubic_eval _ _ _ _ _ _ _).trans hit) dv low
  · exact discard b (regular fp pair.1 _ _ _ _) rep.xpos le.le
      ((cubic_eval _ _ _ _ _ _ _).trans hit) dv low

theorem make (hp : n.Prime) (fm : Form n F D E) (room : Room F E B) : Test n F D E B := by
  have fp : 0 < F := by have := fm.2;omega
  exact ⟨fm,room,Poly3.fast_prime hp fp _ _,Poly3.fast_prime hp fp _ _,Poly3.fast_prime hp fp _ _⟩

def Check (n F : ℕ) :=
  let r := (n-1)/F
  let E := r/F
  Test n F (r%F) E (2*E/F+1)

theorem Check.prime (h : Check n F) (two : 2 ≤ n)
    (localDiv : ShortSeeds.Fourth.Common n F) : n.Prime :=
  Test.prime h two localDiv

theorem minimal (room : Room F E B) (pos : 0 < F) : Room F E (2*E/F+1) := by
  have le : 2*E/F+1 ≤ B := (Nat.div_lt_iff_lt_mul pos).mpr
    (by rw [mul_comm B];exact room.2.1)
  have lt : 2*E < (2*E/F+1)*F := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  exact ⟨Nat.succ_pos _,by rwa [mul_comm F],(Nat.mul_le_mul_left 4
    (Nat.pow_le_pow_left le 3)).trans room.2.2⟩

theorem direct (hp : n.Prime) (div : F ∣ n-1) (big : sizeGate n ≤ F) : Check n F := by
  let r := (n-1)/F
  have fp : 0 < F := lt_of_lt_of_le (by unfold sizeGate;positivity) big
  have fm : Form n F (r%F) (r/F) := by
    refine ⟨?_,Nat.mod_lt _ fp⟩
    rw [Nat.mod_add_div]
    unfold r
    rw [Nat.mul_div_cancel' div,Nat.sub_add_cancel hp.one_lt.le]
  obtain ⟨B,ok⟩ := room_of_gate fm big hp.two_le
  exact make hp fm (minimal ok fp)

end BitRace.DigitClass.Lifting
