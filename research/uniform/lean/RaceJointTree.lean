import RaceJointSigns

/-! 由证书给出共用前缀的树，核验时独立检查所有输出位置。
    分叉共用一次交叉乘积。乘法计数含平方，不含装载、模约化和控制。 -/
namespace BitRace.OrbitEnd.Joint
open PlusTrace

inductive Tree where
  | tip
  | emit (t : Tree)
  | after (t : Tree)
  | left (t : Tree)
  | right (t : Tree)
  | fork (l r : Tree)
  deriving Repr

namespace Tree

def keys (k : ℕ) : Tree → List ℕ
  | .tip => [k]
  | .emit t => k :: keys k t
  | .after t => keys k t ++ [k]
  | .left t => keys (2*k) t
  | .right t => keys (2*k+1) t
  | .fork l r => keys (2*k) l ++ keys (2*k+1) r

def products : Tree → ℕ
  | .tip => 0
  | .emit t | .after t => t.products
  | .left t | .right t => 2+t.products
  | .fork l r => 3+l.products+r.products

variable {R : Type} [CommRing R] (a : R)

def read (z : R × R) : Tree → List R
  | .tip => [z.1]
  | .emit t => z.1 :: read z t
  | .after t => read z t ++ [z.1]
  | .left t => read (z.1^2-2,z.1*z.2-a) t
  | .right t => read (z.1*z.2-a,z.2^2-2) t
  | .fork l r =>
    let m := z.1*z.2-a
    read (z.1^2-2,m) l ++ read (m,z.2^2-2) r

theorem even (k : ℕ) : pair a (2*k)=
    ((pair a k).1^2-2,(pair a k).1*(pair a k).2-a) := by
  by_cases h : k=0
  · subst k
    simp [pair]
    constructor <;> ring
  rw [pair,ite_eq_right (by omega : 2*k≠0)]
  simp only [show 2*k/2=k by omega,show 2*k%2=0 by omega,ite_true]

theorem odd (k : ℕ) : pair a (2*k+1)=
    ((pair a k).1*(pair a k).2-a,(pair a k).2^2-2) := by
  rw [pair,ite_eq_right (by omega : 2*k+1≠0)]
  simp only [show (2*k+1)/2=k by omega,ite_eq_right (by omega : (2*k+1)%2≠0)]

theorem correct (t : Tree) (k : ℕ) :
    read a (pair a k) t = (keys k t).map (fun j => (pair a j).1) := by
  induction t generalizing k with
  | tip => rfl
  | emit t ih => simp only [read,keys,List.map_cons,ih]
  | after t ih => simp only [read,keys,List.map_append,List.map_cons,List.map_nil,ih]
  | left t ih => rw [read,←even,ih,keys]
  | right t ih => rw [read,←odd,ih,keys]
  | fork l r il ir =>
    simp only [read,keys,List.map_append,←il,←ir,even,odd]

def run (a : R) (t : Tree) := read a (a,a^2-2) t

theorem start (t : Tree) :
    run a t = (keys 1 t).map (fun j => (pair a j).1) := by
  have h : pair a 1=(a,a^2-2) := by
    rw [odd a 0]
    simp [pair]
    ring
  rw [run,←h,correct]

end Tree
end BitRace.OrbitEnd.Joint
