import RaceSextWindow

/-! 变次数门的计数核心。只使用单个剩余域内的轨道。 -/
namespace BitRace.Sext
open Polynomial
variable {K : Type*} [Field K] {D n q y : ℕ}

theorem quotientAction [Fact q.Prime] [CharP K q] {r a : K}
    (pair : n=q*y) (test : (r+a)^n=r^n+a) (fixed : a^q=a) :
    (r+a)^y=r^y+a := by
  have h : ((r+a)^y-(r^y+a))^q=0 := by
    rw [sub_pow_char,add_pow_char (r^y) a q,fixed,←pow_mul,←pow_mul,mul_comm y,←pair,test,sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)

theorem distinct {I : Type} (f : I → K[X]) (r : Fin D → K) (start : K)
    (orbit : Function.Injective r) (polys : Function.Injective f)
    (deg : ∀ u, (f u).natDegree < D)
    (transport : ∀ u (i : Fin D), (f u).eval (r i) = (f u).eval start ^ (n^i.val)) :
    Function.Injective (fun u => (f u).eval start) := by
  intro u v e
  apply polys
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ orbit
  · intro i
    rw [eval_sub,transport,transport,show (f u).eval start=(f v).eval start from e,sub_self]
  rw [Fintype.card_fin]
  exact lt_of_le_of_lt (natDegree_sub_le ..) (max_lt (deg u) (deg v))

abbrev Box (D : ℕ) := Fin (D.sqrt+1) × Fin (D.sqrt+1)

def expPair (q y : ℕ) (w : Box D) := q^w.1.val*y^w.2.val

theorem obstruct {I : Type} [Fintype I] (f : I → K[X]) (r : Fin D → K) (start : K)
    (orbit : Function.Injective r) (polys : Function.Injective f)
    (deg : ∀ u, (f u).natDegree < D)
    (transport : ∀ u (i : Fin D), (f u).eval (r i) = (f u).eval start ^ (n^i.val))
    (pos : 0<q) (yp : 0<y) (pair : n=q*y)
    (mass : n^D.sqrt < Fintype.card I)
    (idx : Box D → Fin D)
    (action : ∀ u w, (f u).eval start ^ expPair q y w = (f u).eval (r (idx w))) :
    ¬Function.Injective (expPair (D:=D) q y) := by
  intro unique
  obtain ⟨v,w,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by
    simp only [Box,Fintype.card_prod,Fintype.card_fin]
    exact Nat.sqrt_lt.mp (Nat.lt_succ_self _))
  have small (z : Box D) : expPair q y z ≤ n^D.sqrt := by
    rw [pair,mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right pos (Nat.le_of_lt_succ z.1.isLt))
      (Nat.pow_le_pow_right yp (Nat.le_of_lt_succ z.2.isLt))
  have ident : (X : K[X])^expPair q y v-X^expPair q y w=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (distinct f r start orbit polys deg transport)
    · intro u
      simp only [eval_sub,eval_pow,eval_X,action,h,sub_self]
    exact lt_of_le_of_lt (natDegree_sub_le ..) (by
      rw [natDegree_X_pow,natDegree_X_pow]
      exact lt_of_le_of_lt (max_le (small v) (small w)) mass)
  have e := congrArg natDegree (sub_eq_zero.mp ident)
  rw [natDegree_X_pow,natDegree_X_pow] at e
  exact ne (unique e)

#print axioms quotientAction
#print axioms distinct
#print axioms obstruct
end BitRace.Sext
