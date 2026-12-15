import RaceInlineDirect

/-! 先遍历右支，在每个输出处直接累乘，最左侧输出留作顶层等式检查。
    树的形状和输出位置仍由原布局判定核验。 -/
namespace BitRace.OrbitEnd.Inline
open Joint PlusTrace

variable {R : Type} [CommRing R] (a : R)

def push (v c : R) := (v-2)*c

def consume (z : R × R) (c : R) : Tree → R
  | .tip => push z.1 c
  | .emit t => push z.1 (consume z c t)
  | .after t => consume z (push z.1 c) t
  | .left t => consume (z.1^2-2,z.1*z.2-a) c t
  | .right t => consume (z.1*z.2-a,z.2^2-2) c t
  | .fork l r =>
    let m := z.1*z.2-a
    let d := consume (m,z.2^2-2) c r
    consume (z.1^2-2,m) d l

def peel (z : R × R) (c : R) : Tree → R × R
  | .tip => (z.1,c)
  | .emit t => (z.1,consume a z c t)
  | .after t => peel z (push z.1 c) t
  | .left t => peel (z.1^2-2,z.1*z.2-a) c t
  | .right t => peel (z.1*z.2-a,z.2^2-2) c t
  | .fork l r =>
    let m := z.1*z.2-a
    let d := consume a (m,z.2^2-2) c r
    peel (z.1^2-2,m) d l

theorem consumeEq (t : Tree) (z : R × R) (c : R) :
    consume a z c t=(Tree.read a z t).foldr push c := by
  induction t generalizing z c with
  | tip => rfl
  | emit t ih => rw [consume,Tree.read,List.foldr_cons,ih]
  | after t ih => rw [consume,Tree.read,List.foldr_append,ih];rfl
  | left t ih => rw [consume,Tree.read,ih]
  | right t ih => rw [consume,Tree.read,ih]
  | fork l r il ir => simp only [consume,Tree.read,List.foldr_append,il,ir]

theorem peelEq (t : Tree) (z : R × R) (c : R) :
    ∃ b bs, Tree.read a z t=b::bs ∧ peel a z c t=(b,bs.foldr push c) := by
  induction t generalizing z c with
  | tip => exact ⟨_,[],rfl,rfl⟩
  | emit t => exact ⟨_,_,rfl,by rw [peel,consumeEq]⟩
  | after t ih =>
    obtain ⟨b,bs,e,h⟩ := ih z (push z.1 c)
    exact ⟨b,bs++[z.1],by rw [Tree.read,e,List.cons_append],by rw [peel,h,List.foldr_append];rfl⟩
  | left t ih => rw [Tree.read,peel];apply ih
  | right t ih => rw [Tree.read,peel];apply ih
  | fork l r il _ =>
    let m := z.1*z.2-a
    let v := Tree.read a (m,z.2^2-2) r
    obtain ⟨b,bs,e,h⟩ := il (z.1^2-2,m) (v.foldr push c)
    refine ⟨b,bs++v,?_,?_⟩
    · simp only [Tree.read,m,v] at *
      rw [e,List.cons_append]
    · simp only [peel,consumeEq,List.foldr_append,m,v] at *
      exact h

theorem pushEq (xs : List R) (c : R) :
    xs.foldr push c=(xs.map (fun v => v-2)).prod*c := by
  induction xs with
  | nil => simp
  | cons v xs ih => rw [List.foldr_cons,push,ih,List.map_cons,List.prod_cons,mul_assoc]

end BitRace.OrbitEnd.Inline
