import LucasRadixPair
/-! 允许任意多旧寄存器。最后两项的主项或同时消去，或留下偶数次数。 -/
namespace LucasRadix
open Polynomial
variable {F : Type} [Field F]

theorem fence (g r : F[X]) (c : F) (d : ℕ) (h : r.natDegree ≤ 6*d)
    (o : Odd d) : (C c*g^2+r).natDegree ≠ 7*d := by
  have l : 6*d < 7*d := by obtain ⟨k,hk⟩ := o; omega
  by_cases a : c=0
  · simp only [a,map_zero,zero_mul,zero_add];omega
  have e : (C c*g^2).natDegree=2*g.natDegree := by
    rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr a) _, natDegree_pow]
  by_cases b : 6*d < 2*g.natDegree
  · rw [natDegree_add_eq_left_of_natDegree_lt (by omega),e]
    obtain ⟨k,hk⟩ := o
    omega
  have i := natDegree_add_le (C c*g^2) r
  omega

theorem fourSquares (g u v w : F[X]) (a b s t : F) (d : ℕ) (o : Odd d)
    (i : g.natDegree ≤ 4*d) (j : u.natDegree ≤ 2*d)
    (k : v.natDegree ≤ 2*d) (l : w.natDegree ≤ 4*d) :
    (C s*(C a*g+u)^2+C t*(C b*g+v)^2+w).natDegree ≠ 7*d := by
  rw [show C s*(C a*g+u)^2+C t*(C b*g+v)^2+w =
      C (s*a^2+t*b^2)*g^2+
       (C s*((C (2*a)*g)*u+u^2)+C t*((C (2*b)*g)*v+v^2)+w) by
      simp only [map_add,map_mul,map_pow,map_ofNat];ring]
  apply fence _ _ _ _ _ o
  have mul (x y : F[X]) := natDegree_mul_le (p:=x) (q:=y)
  have lin (x : F) (y : F[X]) : (C x*y).natDegree≤y.natDegree := by
    simpa using mul (C x) y
  have term (x : F[X]) (r : F) (h : x.natDegree≤2*d) :
      (C r*g*x+x^2).natDegree≤6*d := by
    apply (natDegree_add_le _ _).trans
    have m := mul (C r*g) x
    have q := lin r g
    rw [natDegree_pow]
    omega
  apply (natDegree_add_le _ _).trans
  refine max_le ?_ (by omega)
  exact (natDegree_add_le _ _).trans (max_le ((lin _ _).trans (term _ _ j))
    ((lin _ _).trans (term _ _ k)))

end LucasRadix
