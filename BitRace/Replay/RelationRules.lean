import BitRace.Replay.RelationProjection

/-! Syntactic rules for combining local products. Even a duplicate
factor can be derived from a small diamond of distinct labels. -/
namespace BitRace.Relations

open Finset
variable {I J : Type} [Fintype J] [DecidableEq I] {E : J → Link I}
    {a b c d e i : I} {u v : ℕ}

def Has (E : J → Link I) (a b c : I) := ∃ s, E s = ⟨a,b,c⟩

theorem self (E : J → Link I) (i : I) : Projects E i i 1 :=
  ⟨fun _ => 0,fun _ => by simp⟩

omit [Fintype J] in
private theorem row (E : J → Link I) (s : J) (k : I) :
    matrix E s k = basis (E s).a k + basis (E s).b k - basis (E s).c k := by
  simp only [matrix,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem append (hu : Projects E i a u) (hv : Projects E i b v)
    (link : Has E a b c) : Projects E i c (u+v) := by
  classical
  obtain ⟨f,hf⟩ := hu
  obtain ⟨g,hg⟩ := hv
  obtain ⟨s,eq⟩ := link
  refine ⟨fun j => f j + g j + if j = s then 1 else 0,?_⟩
  intro k
  simp only [add_mul,sum_add_distrib,hf,hg,ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,
    ↓reduceIte,Nat.cast_add]
  rw [row,eq]
  dsimp
  ring

/-- a*c=d, a*d=e, b*c=e force a*a=b, without a self-product row. -/
theorem diamond (left : Has E a c d) (right : Has E a d e) (base : Has E b c e) :
    Projects E a b 2 := by
  classical
  obtain ⟨s,hs⟩ := left
  obtain ⟨t,ht⟩ := right
  obtain ⟨z,hz⟩ := base
  refine ⟨fun j => (if j = s then 1 else 0) + (if j = t then 1 else 0) -
      (if j = z then 1 else 0),?_⟩
  intro k
  simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,ite_mul,zero_mul,one_mul,
    sum_ite_eq',mem_univ,↓reduceIte,Nat.cast_ofNat]
  rw [row,row,row,hs,ht,hz]
  dsimp
  ring

end BitRace.Relations
