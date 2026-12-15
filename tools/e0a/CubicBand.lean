import CubicSharp

/-! 对整个短商区间使用同一条三次式。 -/
namespace BitRace.CubicGate.Actual.Parts

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Form.val (f : Form) (n x : ℤ) := f.a*n + f.b*x + f.c*x^2 + f.d*x^3

def Form.valid (f : Form) (n F r : ℤ) :=
  F^3 ∣ f.val n r ∧ F^2 ∣ f.b+2*f.c*r+3*f.d*r^2 ∧ F ∣ f.c+3*f.d*r

theorem liftForm {f : Form} {n F r x : ℤ}
    (v : f.valid n F r) (h : F ∣ x-r) : F^3 ∣ f.val n x := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := v
  obtain ⟨k,hk⟩ := h
  have e : x=r+F*k := by omega
  refine ⟨a+b*k+c*k^2+f.d*k^3,?_⟩
  unfold Form.val at *
  rw [e]
  linear_combination ha + F*k*hb + F^2*k^2*hc

theorem band {f : Form} {n F r x y U V : ℕ}
    (v : f.valid n F r) (h : x ≡ r [MOD F]) (cp : n.Coprime F)
    (e : n=x*y) (xu : x≤U) (yv : y≤V)
    (ht : |f.a| * (V:ℤ)+|f.b|+|f.c| * U+|f.d| * (U:ℤ)^2 < (F:ℤ)^3) :
    f.val n x=0 := by
  have g := liftForm v h.symm.dvd
  let w : ℤ := f.a*y+f.b+f.c*x+f.d*(x:ℤ)^2
  have ew : f.val n x=(x:ℤ)*w := by
    unfold Form.val w
    rw [e,Nat.cast_mul]
    ring
  rw [ew] at g ⊢
  have c := cp.of_dvd_left (show x ∣ n from ⟨y,e⟩)
  have cc : IsCoprime ((F:ℤ)^3) (x:ℤ) := by
    have bx := Nat.gcd_eq_gcd_ab (F^3) x
    rw [show Nat.gcd (F^3) x=1 from c.symm.pow_left 3] at bx
    exact ⟨Nat.gcdA (F^3) x,Nat.gcdB (F^3) x,by push_cast at bx; rw [mul_comm _ ((F:ℤ)^3),mul_comm _ (x:ℤ)]; exact bx.symm⟩
  have dv := cc.dvd_of_dvd_mul_left g
  have hw : |w| < (F:ℤ)^3 := by
    have x' : (x:ℤ)≤U := by exact_mod_cast xu
    have y' : (y:ℤ)≤V := by exact_mod_cast yv
    unfold w
    apply lt_of_le_of_lt _ ht
    calc
      _ ≤ |f.a*y|+|f.b|+|f.c*x|+|f.d*(x:ℤ)^2| :=
        (abs_add_le _ _).trans (add_le_add_left
          ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
      _ ≤ _ := by
        simp only [abs_mul,abs_pow,Int.abs_natCast]
        gcongr
  have wz : w=0 := by
    by_contra ne
    have da : (F:ℤ)^3 ∣ |w| := by rcases le_total 0 w with t|t; rwa [abs_of_nonneg t]; rwa [abs_of_nonpos t,dvd_neg]
    have l := Int.le_of_dvd (abs_pos.mpr ne) da
    exact (not_le_of_gt hw) l
  rw [wz,mul_zero]

/-- 两个剩余类分别使用一个小系数三次式。 -/
theorem bandPrime {n d D F p U L V : ℕ}
    (ns : ∀ a : ℕ, n≠a*a) (pr : p.Prime) (dp : p ∣ n) (o : orbit n d p)
    (hd : d ∣ phi n) (fd : F ∣ d) (low : D≤d)
    (hi : U=n/(stride n*D+1)) (lo : ∀ x, D≤phi x → L≤x) (lp : 0<L) (vy : V=n/L)
    (test : ∀ r ∈ [n%F,n^2%F], ∃ f : Form, f.valid n F r ∧
      |f.a| * (V:ℤ)+|f.b|+|f.c| * U+|f.d| * (U:ℤ)^2 < (F:ℤ)^3 ∧
      ∀ x : ℕ, 1<x → L≤x → x≤U → x ≡ r [MOD F] → x ∣ n → f.val n x ≠ 0) :
    n.Prime := by
  obtain ⟨q,e⟩ := dp
  have q0 : q≠0 := by intro z; subst q; apply ns 0; simpa using e
  by_cases hq : q=1
  · rwa [e,hq,mul_one]
  obtain ⟨x,xp,⟨y,eq⟩,up,g,alt⟩ := window fd e pr.one_lt (by omega) ns hd o low
  have xl := lo x g
  have xu : x≤U := hi.symm ▸ up
  have yv : y≤V := by
    rw [vy,Nat.le_div_iff_mul_le lp,eq,mul_comm y]
    exact Nat.mul_le_mul_right y xl
  have take (r : ℕ) (mem : r ∈ [n%F,n^2%F]) (h : x ≡ r [MOD F]) : False := by
    obtain ⟨f,a,b,c⟩ := test r mem
    exact c x xp xl xu h ⟨y,eq⟩ (band a h (cop (dvd_trans fd hd)) eq xu yv b)
  exfalso
  rcases alt with a|a
  · exact take (n%F) (by simp) (a.trans (Nat.mod_modEq _ _).symm)
  exact take (n^2%F) (by simp) (a.trans (Nat.mod_modEq _ _).symm)

end BitRace.CubicGate.Actual.Parts
