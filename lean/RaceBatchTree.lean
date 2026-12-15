import RaceBatchReduce

/-! 平衡乘积树，每个内部节点缓存两棵子树的首一乘积。
    先对孩子的乘积取余，到叶只读剩余的常数。 -/
namespace BitRace.PlusTrace.Batch
variable {R : Type} [CommRing R]

inductive Node (R : Type) where
  | leaf (x : R)
  | fork (m : List R) (l r : Node R)

def modulus : Node R → List R
  | .leaf x => [x]
  | .fork m _ _ => m

def branch (l r : Node R) := Node.fork (join (modulus l) (modulus r)) l r

def grow (f : ℕ → Node R) (a : ℕ) : ℕ → Node R
  | 0 => f a
  | e+1 => branch (grow f a e) (grow f (a+2^e) e)

def sweep : Node R → List R → R
  | .leaf x,p => value x p
  | .fork _ l r,p => sweep l (reduce (modulus l) p) * sweep r (reduce (modulus r) p)

theorem splitRange {P : ℕ → Prop} {a e : ℕ} :
    (∀ i < 2^(e+1), P (a+i)) ↔
    (∀ i < 2^e, P (a+i)) ∧ (∀ i < 2^e, P (a+2^e+i)) := by
  rw [pow_succ]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega),fun i hi => by rw [Nat.add_assoc];exact h _ (by omega)⟩
  · rintro ⟨hl,hr⟩ i hi
    by_cases ht : i<2^e
    · exact hl i ht
    · rw [show a+i=a+2^e+(i-2^e) by omega]
      exact hr _ (by omega)

theorem leafVal (x y : R) : monic x (modulus (.leaf y))=x-y := by
  simp [monic,modulus,value]

theorem branchVal (x : R) (l r : Node R) : monic x (modulus (branch l r))=
    monic x (modulus l)*monic x (modulus r) := val_join _ _ _

def points (g : ℕ → R) (a e : ℕ) := grow (fun i => .leaf (g i)) a e

theorem root (g : ℕ → R) (a e i : ℕ) (hi : i<2^e) :
    monic (g (a+i)) (modulus (points g a e))=0 := by
  induction e generalizing a i with
  | zero =>
    have : i=0 := by simp at hi;omega
    simp [this,points,grow,leafVal]
  | succ e ih =>
    rw [points,grow,branchVal]
    rw [pow_succ] at hi
    by_cases ht : i<2^e
    · exact mul_eq_zero_of_left (ih a i ht) _
    · rw [show a+i=a+2^e+(i-2^e) by omega]
      exact mul_eq_zero_of_right _ (ih (a+2^e) (i-2^e) (by omega))

theorem sweep_unit (g : ℕ → R) (a e : ℕ) (p : List R) :
    IsUnit (sweep (points g a e) p) ↔ ∀ i < 2^e, IsUnit (value (g (a+i)) p) := by
  induction e generalizing a p with
  | zero => simp [points,grow,sweep]
  | succ e ih =>
    change IsUnit (sweep (points g a e) (reduce (modulus (points g a e)) p) *
      sweep (points g (a+2^e) e) (reduce (modulus (points g (a+2^e) e)) p)) ↔ _
    rw [IsUnit.mul_iff,ih,ih,splitRange (P := fun j => IsUnit (value (g j) p))]
    have h (b : ℕ) (i : ℕ) (hi : i < 2^e) :=
      val_reduce (g (b+i)) _ p (root g b e i hi)
    exact and_congr (forall_congr' fun i => forall_congr' fun hi => by rw [h a i hi])
      (forall_congr' fun i => forall_congr' fun hi => by rw [h (a+2^e) i hi])

end BitRace.PlusTrace.Batch
