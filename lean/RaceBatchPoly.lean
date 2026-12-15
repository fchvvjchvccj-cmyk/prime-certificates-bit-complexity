import RaceCrossBarrier

/-! 低次在先的系数列。首一式只保存移到等号右边的低次项。
    全部运算在交换环内完成，允许零因子。 -/
namespace BitRace.PlusTrace.Batch
variable {R : Type} [CommRing R]

def value (x : R) : List R → R
  | [] => 0
  | a :: p => a+x*value x p

def plus : List R → List R → List R
  | [],q => q
  | a::p,[] => a::p
  | a::p,b::q => (a+b)::plus p q

def scale (a : R) (p : List R) := p.map (a*·)

def times : List R → List R → List R
  | [],_ => []
  | a::p,q => plus (scale a q) (0 :: times p q)

theorem val_add (x : R) (p q : List R) : value x (plus p q)=value x p+value x q := by
  induction p generalizing q with
  | nil => simp [plus,value]
  | cons a p ih => cases q <;> simp [plus,value,ih];ring

theorem len_add (p q : List R) : (plus p q).length=max p.length q.length := by
  induction p generalizing q with
  | nil => simp [plus]
  | cons a p ih => cases q <;> simp [plus,ih]

theorem val_scale (x a : R) (p : List R) : value x (scale a p)=a*value x p := by
  unfold scale
  induction p with
  | nil => simp [value]
  | cons b p ih => simp [value,ih];ring

theorem val_mul (x : R) (p q : List R) : value x (times p q)=value x p*value x q := by
  induction p with
  | nil => simp [times,value]
  | cons a p ih => rw [times,val_add,val_scale,value,ih,value];ring

theorem len_mul (p q : List R) : (times p q).length ≤ p.length+q.length := by
  induction p with
  | nil => simp [times]
  | cons a p ih => rw [times,len_add];simp only [scale,List.length_map,List.length_cons];omega

theorem val_append (x : R) (p q : List R) :
    value x (p++q)=value x p+x^p.length*value x q := by
  induction p with
  | nil => simp [value]
  | cons a p ih => simp [value,ih,pow_succ];ring

theorem val_zero (x : R) (k : ℕ) : value x (List.replicate k 0)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,value,ih]

def monic (x : R) (p : List R) := x^p.length-value x p
def join (p q : List R) :=
  plus (List.replicate p.length 0 ++ q)
    (plus (List.replicate q.length 0 ++ p) (scale (-1) (times p q)))

theorem len_join (p q : List R) : (join p q).length=p.length+q.length := by
  simp only [join,len_add,List.length_append,List.length_replicate,scale,List.length_map]
  have := len_mul p q
  omega

theorem val_join (x : R) (p q : List R) : monic x (join p q)=monic x p*monic x q := by
  unfold monic
  rw [len_join,pow_add]
  simp only [join,val_add,val_append,val_zero,List.length_replicate,val_scale,val_mul]
  ring

def full (p : List R) := scale (-1) p ++ [1]

theorem val_full (x : R) (p : List R) : value x (full p)=monic x p := by
  rw [full,val_append,val_scale,monic]
  simp [value,scale];ring

end BitRace.PlusTrace.Batch
