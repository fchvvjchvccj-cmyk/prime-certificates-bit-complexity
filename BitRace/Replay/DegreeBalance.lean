import BitRace.Replay.DegreePick

/-! Pick an admissible split within two orbits of halfway.
Only a small auxiliary group is factored, and the choice itself
only needs the two lowest bits of its index. -/
namespace BitRace.PowerClass.Degree
open Polynomial
variable {n h m k : ℕ}

def mid (m : ℕ) :=
  if m=2 then 1 else if m%2=1 then m/2 else if m%4=0 then m/2-1 else m/2-2

theorem balanced (two : 2 ≤ m) :
    0 < mid m ∧ 2*mid m ≤ m ∧ m ≤ 2*mid m+4 ∧ (mid m).Coprime m := by
  by_cases pair : m=2
  · subst m;decide
  have almost {u a : ℕ} (eq : m=2*u+a) (cp : u.Coprime a) : u.Coprime m := by
    rw [eq,add_comm]
    simpa only [Nat.Coprime,Nat.gcd_add_mul_right_right] using cp
  unfold mid
  rw [ite_eq_right pair]
  split
  next odd =>
    refine ⟨by omega,by omega,by omega,?_⟩
    exact almost (a:=1) (by omega) (Nat.coprime_one_right _)
  next even =>
    split
    next four =>
      refine ⟨by omega,by omega,by omega,?_⟩
      exact almost (a:=2) (by omega) (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
    next second =>
      refine ⟨by omega,by omega,by omega,?_⟩
      exact almost (a:=4) (by omega)
        ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right 2)

structure Piece (n : ℕ) where
  left : (ZMod n)[X]
  right : (ZMod n)[X]

def Piece.Product (h : ℕ) (F : Piece n) :=
  F.left.Monic ∧ F.right.Monic ∧ F.left*F.right=cyclotomic h (ZMod n)

def Piece.Pass (h : ℕ) (F : Piece n) :=
  F.Product h ∧ Nat.gcd F.left.natDegree h.totient ∣ period n h

theorem Piece.sound [NeZero h] [IsCyclic (ZMod h)ˣ] {F : Piece n}
    (hi : 1<h) (u : n.Coprime h) (ok : F.Pass h) : Restricts n h :=
  local_degree hi u ok.1.1 ⟨_,ok.1.2.2.symm⟩ ok.2

theorem supply (hp : n.Prime) (cp : n.Coprime h) (hi : 1<h)
    (fit : k ≤ Lower.index n h) (ok : k.Coprime (Lower.index n h)) :
    ∃ F : Piece n, F.Pass h ∧ F.left.natDegree=k*period n h := by
  let : Fact n.Prime := ⟨hp⟩
  obtain ⟨P,Q,l,r,prod,sz⟩ := any_degree cp (by omega) fit
  refine ⟨⟨P,Q⟩,⟨⟨l,r,prod⟩,?_⟩,sz⟩
  change Nat.gcd P.natDegree h.totient ∣ period n h
  rw [sz,valid_index cp (by omega) ok]

theorem middle (hp : n.Prime) (cp : n.Coprime h) (hi : 1<h)
    (two : 2 ≤ Lower.index n h) :
    ∃ F : Piece n, F.Pass h ∧ 0 < F.left.natDegree ∧
      F.left.natDegree ≤ F.right.natDegree ∧
      F.right.natDegree ≤ F.left.natDegree + 4*period n h := by
  let : Fact n.Prime := ⟨hp⟩
  obtain ⟨a,b,c,t⟩ := balanced two
  obtain ⟨F,ok,size⟩ := Degree.supply hp cp hi (k:=mid (Lower.index n h)) (by omega) t
  have add : F.left.natDegree+F.right.natDegree=h.totient := by
    rw [← ok.1.1.natDegree_mul ok.1.2.1,ok.1.2.2,natDegree_cyclotomic]
  rw [count cp (by omega),size] at add
  have lt := live (by omega : 0<h) cp
  have lo := Nat.mul_le_mul_right (period n h) b
  have hi' := Nat.mul_le_mul_right (period n h) c
  exact ⟨F,ok,by rw [size];exact Nat.mul_pos a lt,by rw [size];nlinarith,by rw [size];nlinarith⟩

end BitRace.PowerClass.Degree
