import RaceSumThreshold

/-! 覆盖 1 模 M 的非平凡因子，无需排除首行。每段多项式至多留下四个整数。 -/
namespace BitRace.OrbitEnd.Joint.SumGate
open PlusTrace Credit
variable {n F H M R u v t x y : ℕ}

namespace Quartic
open Polynomial
variable {Q L A B : ℕ}

noncomputable def poly (c : Vec) : Polynomial ℤ :=
  C c.1*X^0+C c.2.1*X^1+C c.2.2.1*X^2+C c.2.2.2.1*X^3+C c.2.2.2.2*X^4

theorem degreeBound (c : Vec) : (poly c).natDegree≤4 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  simp only [poly,coeff_add,coeff_C_mul_X_pow]
  simp [show i≠0 by omega,show i≠1 by omega,show i≠2 by omega,
    show i≠3 by omega,show i≠4 by omega]

theorem nonzero {c : Vec} (h : c≠0) : poly c≠0 := by
  intro hz
  have e (i : ℕ) := congrArg (fun p : Polynomial ℤ => p.coeff i) hz
  have a := e 0
  have b := e 1
  have d := e 2
  have f := e 3
  have g := e 4
  simp only [poly,coeff_add,coeff_C_mul_X_pow,coeff_zero] at a b d f g
  norm_num at a b d f g
  exact h (by simp [Prod.ext_iff,a,b,d,f,g])

theorem candidates (ha : 0<A) (hb : A≤B) (hn : 0<n)
    (gap : 5^5*n^3*B^3<M^10*A^3) :
    ∃ z : Vec, z≠0 ∧ fits z M n ∧ height z A B≤(A:ℤ)^2*M^2 ∧
    (poly z).roots.card≤4 ∧ ∀ u : ℕ, A≤u → u≤B → 1+M*u ∣ n → (u:ℤ) ∈ (poly z).roots := by
  obtain ⟨z,hz,f,e⟩ := existsShort ha hb hn gap
  have hm : 0<M := by by_contra! h;rw [show M=0 by omega] at gap;simp at gap
  refine ⟨z,hz,f,e,(card_roots' _).trans (degreeBound z),?_⟩
  intro u l r hd
  apply (mem_roots (nonzero hz)).mpr
  have eq : val z u=0 := vanishes f (by exact_mod_cast hd) (by exact_mod_cast hm)
    (by exact_mod_cast ha) (by exact_mod_cast l) (by exact_mod_cast r) e
  simpa [val,poly,IsRoot] using eq

theorem shape (two : 2≤n) (a : Aligned n F H) (h : H ∣ n+1) (cp : F.Coprime H)
    (bad : ¬ n.Prime) : ∃ u, 0<u ∧ F*H*u<n ∧ 1+F*H*u ∣ n ∧ 1+F*H*u<n := by
  obtain ⟨x,y,e,hx,hy,xf,xh,_⟩ := factors two a h bad
  obtain ⟨u,hu⟩ := cp.mul_dvd_of_dvd_of_dvd xf xh
  have hlt : x<n := by rw [e];nlinarith
  have hp : 0<u := by by_contra! hl;rw [show u=0 by omega,mul_zero] at hu;omega
  exact ⟨u,hp,by omega,⟨y,by rw [show 1+F*H*u=x by omega,e]⟩,by omega⟩

theorem bands (hQ : 1<Q) (hn : 0<n) (gap : 5^5*n^3*Q^3<M^10) (i : ℕ) :
    ∃ z : Vec, z≠0 ∧ fits z M n ∧ height z (Q^i:ℕ) (Q^(i+1):ℕ)≤((Q^i:ℕ):ℤ)^2*M^2 ∧
    (poly z).roots.card≤4 ∧ ∀ u : ℕ, Q^i≤u → u≤Q^(i+1) → 1+M*u ∣ n → (u:ℤ) ∈ (poly z).roots := by
  apply candidates (by positivity) (Nat.pow_le_pow_right (by omega) (by omega)) hn
  rw [pow_succ' Q i,mul_pow,←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right gap (by positivity)

theorem certify (two : 2≤n) (a : Aligned n F H) (h : H ∣ n+1) (cp : F.Coprime H)
    (hQ : 1<Q) (cap : n≤F*H*Q^L)
    (rows : ∀ i : ℕ, i<L → ∃ c : Vec, fits c (F*H:ℕ) n ∧
      height c (Q^i:ℕ) (Q^(i+1):ℕ)≤((Q^i:ℕ):ℤ)^2*((F*H:ℕ):ℤ)^2 ∧
      ∀ u : ℕ, Q^i≤u → u≤Q^(i+1) → val c u=0 → 1+F*H*u<n → ¬ 1+F*H*u ∣ n) :
    n.Prime := by
  by_contra bad
  obtain ⟨u,hu,lt,dv,proper⟩ := shape two a h cp bad
  have hm : 0<F*H := by by_contra! g;rw [show F*H=0 by omega,zero_mul] at cap;omega
  have huq : u<Q^L := Nat.lt_of_mul_lt_mul_left (lt.trans_le cap)
  let i := Nat.log Q u
  have l : Q^i≤u := Nat.pow_log_le_self _ hu.ne'
  have r : u≤Q^(i+1) := (Nat.lt_pow_succ_log_self hQ u).le
  obtain ⟨c,f,b,e⟩ := rows i (Nat.log_lt_of_lt_pow hu.ne' huq)
  apply e u l r _ proper dv
  exact vanishes f (by exact_mod_cast dv) (by exact_mod_cast hm) (by positivity)
    (by exact_mod_cast l) (by exact_mod_cast r) b
end Quartic
end BitRace.OrbitEnd.Joint.SumGate
