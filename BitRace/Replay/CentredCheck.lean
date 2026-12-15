import BitRace.Replay.CentredShift
import BitRace.Replay.CentredPair

/-! The same stopped Euclidean algorithm applies to both signs
of the centered low digit. -/
namespace BitRace.Centred
variable {F D E x y k N s t : ℤ} {B n : ℕ}

def Near (F D : ℤ) (B : ℕ) (s t : ℤ) :=
  0 < s ∧ s ≤ 2*(B:ℤ) ∧ 2*(B:ℤ)* |t| < F ∧ F ∣ s*D-t

def multiplier (F D : ℤ) (B : ℕ) :=
  DigitClass.obtainPair F.toNat (D%F).toNat (2*B)

theorem approximate (fp : 0 < F) (bp : 0 < B) (D : ℤ) :
    Near F D B (multiplier F D B).1 (multiplier F D B).2 := by
  have range : (D%F).toNat < F.toNat := by
    have a := Int.emod_lt_of_pos D fp
    have b := Int.emod_nonneg D fp.ne'
    omega
  have h := DigitClass.computes range (by omega : 0 < 2*B)
  let w := multiplier F D B
  change DigitClass.Near F.toNat (D%F).toNat (2*B) w.1 w.2 at h
  obtain ⟨l,u,lo,hi,dv⟩ := h
  rw [Int.toNat_of_nonneg fp.le,Nat.cast_mul,Nat.cast_ofNat] at lo hi
  refine ⟨by change 0 < (w.1:ℤ);omega,by change (w.1:ℤ) ≤ _;omega,?_,?_⟩
  · change 2*(B:ℤ)* |w.2| < F
    rw [mul_comm,← abs_of_nonneg (show 0 ≤ 2*(B:ℤ) by positivity),← abs_mul]
    exact abs_lt.mpr ⟨lo,hi⟩
  · rw [Int.toNat_of_nonneg fp.le,Int.toNat_of_nonneg (Int.emod_nonneg _ fp.ne')] at dv
    change F ∣ (w.1:ℤ)*D-w.2
    have e := Int.emod_add_mul_ediv D F
    rw [show (w.1:ℤ)*D-w.2 = (w.1*(D%F)-w.2) + F*(w.1*(D/F)) by
      linear_combination -(w.1:ℤ)*e]
    exact dvd_add dv (dvd_mul_right _ _)

def offset (F E s : ℤ) := s*E%F

def diff (F E s t x k : ℤ) := s*x^2-t*x+offset F E s-s*k

theorem integral (rep : Split F D E x y k) (a : Near F D B s t) :
    F ∣ diff F E s t x k := by
  obtain ⟨m,hm⟩ := a.2.2.2
  refine ⟨s*k*x+m*x-s*E/F,?_⟩
  unfold diff offset
  linear_combination s*x*rep.carry + x*hm + Int.emod_add_mul_ediv (s*E) F - s*rep.mix

theorem close (fm : Form n N F D E B) (a : Near F D B s t)
    (sx : |x| < B) (sk : |k| < B) :
    -F < diff F E s t x k ∧ diff F E s t x k < 2*F := by
  have fp : 0 < F := by have := fm.lower;omega
  have bp : (1:ℤ) ≤ B := by have := fm.pos;omega
  have limit (z : ℤ) (p : |z| ≤ (B:ℤ)^2) : 4* |s*z| ≤ F := by
    rw [abs_mul,abs_of_pos a.1]
    have u := mul_le_mul a.2.1 p (abs_nonneg z) (by positivity)
    nlinarith [fm.extra]
  have right := limit k (by nlinarith)
  have left := limit (x^2) (by rw [abs_pow];nlinarith [abs_nonneg x])
  have middle : 2* |t*x| < F := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left sx.le (abs_nonneg t),a.2.2.1]
  have c : 0 ≤ offset F E s := Int.emod_nonneg _ fp.ne'
  have d : offset F E s < F := Int.emod_lt_of_pos _ fp
  have r := le_abs_self (s*k)
  have r' := neg_le_abs (s*k)
  have l := le_abs_self (s*x^2)
  have l' := neg_le_abs (s*x^2)
  have m := le_abs_self (t*x)
  have m' := neg_le_abs (t*x)
  unfold diff
  omega

theorem two (rep : Split F D E x y k) (fm : Form n N F D E B)
    (a : Near F D B s t) (nz : k ≠ 0) :
    diff F E s t x k = 0 ∨ diff F E s t x k = F := by
  obtain ⟨l,r⟩ := rep.tight fm nz
  obtain ⟨lo,hi⟩ := close fm a l r
  obtain ⟨m,e⟩ := integral rep a
  have pos := fm.lower
  have low : -1 < m := by nlinarith
  have top : m < 2 := by nlinarith
  rcases (show m = 0 ∨ m = 1 by omega) with z|z
  · left;rw [e,z,mul_zero]
  · right;rw [e,z,mul_one]

end BitRace.Centred


/-! Six tests on the positive candidate p-1 handle either sign
without imposing the square-root cutoff on the auxiliary modulus. -/
namespace BitRace.Centred
open DigitClass.Lifting
variable {F D E x y k N s t w : ℤ} {B n p L : ℕ}

def quadratic (D E : ℤ) : Poly3 := ⟨0,1,-D,E⟩

def cubic (F D E s t w : ℤ) : Poly3 :=
  let z := offset F E s-w
  ⟨F*s,-F*t,F*z-t+s*D,z-s*E⟩

theorem zero_root (rep : Split F D E x y 0) : (quadratic D E).atX x = 0 := by
  simp only [quadratic,Poly3.atX]
  linear_combination x*rep.carry-rep.mix

theorem branch_root (rep : Split F D E x y k) (eq : diff F E s t x k = w) :
    (cubic F D E s t w).atX x = 0 := by
  have id' : k*(F*x+1) + D*x = E+x^2 := by
    linear_combination rep.mix-x*rep.carry
  unfold diff at eq
  simp only [cubic,Poly3.atX]
  linear_combination (F*x+1)*eq + s*id'

theorem regular_cubic (fp : 0 < F) (sp : 0 < s) (D E t w : ℤ) :
    (cubic F D E s t w).Regular := Or.inl (show F*s ≠ 0 from (mul_pos fp sp).ne')

def Work (n L : ℕ) (D E : ℤ) (B : ℕ) :=
  let a := multiplier L D B
  Filter n L (quadratic D E) ∧ Filter n L (cubic L D E a.1 a.2 0) ∧
    Filter n L (cubic L D E a.1 a.2 L)

theorem Work.block (job : Work n L D E B) (fm : Form n N L D E B)
    (pr : p.Prime) (dvd : p ∣ n) (sq : p^2 ≤ n)
    (sign : |1+(L:ℤ)*x| = p) : False := by
  have fp : (0:ℤ) < L := by have := fm.lower;omega
  have pos : 0 < L := by omega
  obtain ⟨u,v,w⟩ := job
  obtain ⟨y,k,rep⟩ := extract fm pr dvd sq sign
  by_cases z : k = 0
  · subst k
    exact u.block (Or.inr one_ne_zero) pos pr dvd sq sign (zero_root rep)
  have near := approximate fp fm.pos D
  rcases two rep fm near z with a|a
  · exact v.block (regular_cubic fp near.1 _ _ _ _) pos pr dvd sq sign (branch_root rep a)
  · exact w.block (regular_cubic fp near.1 _ _ _ _) pos pr dvd sq sign (branch_root rep a)

def Signs (n L : ℕ) :=
  ∀ p : ℕ, p.Prime → p ∣ n → ∃ x : ℤ, |1+(L:ℤ)*x| = p

theorem prime (two : 2 ≤ n) (fm : Form n N L D E B)
    (sg : Signs n L) (good : Work n L D E B) : n.Prime := by
  by_contra bad
  have pr := Nat.minFac_prime (show n ≠ 1 by omega)
  have dv := Nat.minFac_dvd n
  obtain ⟨x,hx⟩ := sg _ pr dv
  exact good.block fm pr dv (Nat.minFac_sq_le_self (by omega) bad) hx

theorem done (hp : n.Prime) (L : ℕ) (D E : ℤ) (B : ℕ) : Work n L D E B :=
  ⟨pass hp L _,pass hp L _,pass hp L _⟩

end BitRace.Centred
