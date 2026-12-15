import RaceSquareSeal
import HiddenLocal
import RaceInlineTrace

/-! 迹降阶标记的消去子。导数是次数的平方，任意重数都无需末尾保护平方。 -/
namespace BitRace.Square
open BitRace.Hidden
variable {R : Type} [CommRing R] {n r A B M : ℕ}

theorem compose (a : R) (m j : ℕ) : D (D a m) j = D a (m*j) := by
  obtain ⟨u,v,e,s⟩ := BitRace.OrbitEnd.Inline.roots a
  let g := algebraMap R (QuadraticAlgebra R (-1) a)
  apply (show Function.Injective g from QuadraticAlgebra.algebraMap_injective)
  change u+v=g a at s
  rw [(mapTrace _ _ _).1,(mapTrace _ _ _).1,(mapTrace _ _ _).1,←s,traceD e,traceD e]
  have h : u^m*v^m=1 := by rw [←mul_pow,e,one_pow]
  rw [traceD h,pow_mul,pow_mul]

def slope (x : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | i+2 => x*slope x (i+1)-slope x i+2

theorem slope_eq (x : R) (j : ℕ) : (x-2)*slope x j=D x j-2 := by
  induction j using Nat.twoStepInduction with
  | zero => simp [D,slope]
  | one => simp [D,slope]
  | more j a b => rw [D,slope];linear_combination x*b-a

theorem slope_at (f : ZMod n →+* ZMod r) (x : ZMod n) (two : f x=2) (j : ℕ) :
    f (slope x j)=(j:ZMod r)^2 := by
  induction j using Nat.twoStepInduction with
  | zero => simp [slope]
  | one => simp [slope]
  | more j a b => rw [slope,map_add,map_sub,map_mul,b,a,two,map_ofNat];push_cast;ring

theorem visible (big : 1<n) (take : A*B ∣ n+1) (x : ZMod n)
    (top : D x (A*B)=2) (ne : (D x B-2)*(D x A-2)≠0) :
    ∃ p, Nat.Prime p ∧ ∃ dv : p ∣ n, D (ZMod.castHom dv (ZMod p) x) B≠2 ∧
      D (ZMod.castHom dv (ZMod p) x) A≠2 := by
  let : NeZero n := ⟨by omega⟩
  let good (j p : ℕ) := ∀ dv : p ∣ n, D (ZMod.castHom dv (ZMod p) x) j ≠ 2
  have step (j k : ℕ) (e : j*k=A*B) (p : ℕ) (pr : p.Prime) (dv : p ∣ n)
      (no : ¬good j p) : ∃ t : ZMod n, (D x j-2)*t=0 ∧ ZMod.castHom dv (ZMod p) t≠0 := by
    unfold good at no
    push Not at no
    obtain ⟨_,h⟩ := no
    let : Fact p.Prime := ⟨pr⟩
    let f := ZMod.castHom dv (ZMod p)
    have two : f (D x j)=2 := ((mapTrace f _ _).1).trans h
    refine ⟨slope (D x j) k,by rw [slope_eq,compose,e,top,sub_self],?_⟩
    rw [slope_at f _ two]
    apply pow_ne_zero
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro y
    have l : p ∣ n+1 := y.trans ((dvd_mul_left k j).trans (e.symm ▸ take))
    exact pr.not_dvd_one ((Nat.dvd_add_right dv).mp l)
  obtain ⟨p,pr,dv,h⟩ := Duo.support [B,A] (fun j => D x j-2) good (by
    intro j hj; simp at hj;rcases hj with rfl|rfl
    · exact step _ _ (mul_comm ..)
    · exact step _ _ rfl) (by simpa using ne)
  exact ⟨p,pr,dv,h _ List.mem_cons_self dv,h _ (by simp) dv⟩

end BitRace.Square
