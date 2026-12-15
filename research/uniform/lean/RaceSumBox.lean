import RaceSumQuartic

/-! 有限抽屉原理只用于证明短向量存在。验证已给向量无需找到碰撞。 -/
namespace BitRace.OrbitEnd.Joint.SumGate
open PlusTrace Credit
variable {n F H M R u v t x y : ℕ}

namespace Quartic
abbrev Box (a b c d e : ℕ) := Fin (a+1) × Fin (b+1) × Fin (c+1) × Fin (d+1) × Fin (e+1)

variable {a b c d e : ℕ}
def vec (x : Box a b c d e) : Vec :=
  (x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2.1.val,x.2.2.2.2.val)

theorem distinct : Function.Injective (@vec a b c d e) := by
  rintro ⟨i,j,k,l,m⟩ ⟨p,q,r,s,t⟩ h
  simpa [vec,Fin.ext_iff] using h

theorem diff (i j : Fin (a+1)) : |(i.val:ℤ)-j.val|≤a := by
  rw [abs_le];omega

theorem short (hn : 0<n) (M A B : ℕ)
    (size : n^3<(a+1)*(b+1)*(c+1)*(d+1)*(e+1))
    (budget : a+A*b+A^2*(c+B*d+B^2*e)≤A^2*M^2) :
    ∃ z : Vec, z≠0 ∧ fits z M n ∧ height z A B≤(A:ℤ)^2*M^2 := by
  let : NeZero n := ⟨by omega⟩
  let f : Box a b c d e → ZMod (n^2) × ZMod n :=
    fun x => (base (vec x) M,slope (vec x) M)
  have card : Fintype.card (ZMod (n^2) × ZMod n)<Fintype.card (Box a b c d e) := by
    simp only [Box,Fintype.card_prod,ZMod.card,Fintype.card_fin]
    simpa only [pow_succ, pow_zero,one_mul,mul_assoc] using size
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  refine ⟨vec y-vec x,sub_ne_zero.mpr (fun h => ne (distinct h.symm)),⟨?_,?_⟩,?_⟩
  · have h := ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst eq)).dvd
    rw [Nat.cast_pow] at h
    convert h using 1
    simp only [base,Prod.fst_sub,Prod.snd_sub];ring
  · have h := ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.snd eq)).dvd
    convert h using 1
    simp only [slope,Prod.fst_sub,Prod.snd_sub];ring
  · have bound : (a:ℤ)+A*b+(A:ℤ)^2*(c+(B:ℤ)*d+(B:ℤ)^2*e)≤(A:ℤ)^2*M^2 := by
      exact_mod_cast budget
    apply le_trans _ bound
    unfold height
    simp only [vec,Prod.fst_sub,Prod.snd_sub]
    gcongr <;> apply diff
end Quartic
end BitRace.OrbitEnd.Joint.SumGate
