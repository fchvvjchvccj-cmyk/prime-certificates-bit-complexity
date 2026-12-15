import RaceBatchPoly

/-! 逐位移入系数并以首一式消去溢出项。余数长度始终不超过除式次数。 -/
namespace BitRace.PlusTrace.Batch
variable {R : Type} [CommRing R]

def trim (m p : List R) :=
  plus (p.take m.length) (scale (p[m.length]?.getD 0) m)

theorem len_trim (m p : List R) : (trim m p).length=m.length := by
  simp [trim,len_add,scale]

theorem val_trim (x : R) (m p : List R) (h : monic x m=0)
    (hp : p.length ≤ m.length+1) : value x (trim m p)=value x p := by
  rw [trim,val_add,val_scale]
  by_cases ht : m.length < p.length
  · have he : p.take m.length ++ [p[m.length]] = p :=
      (List.take_succ_eq_append_getElem ht).symm.trans (List.take_of_length_le hp)
    have hv := congrArg (value x) he
    rw [val_append,List.length_take,min_eq_left ht.le] at hv
    rw [List.getElem?_eq_getElem ht,← hv]
    have hm := sub_eq_zero.mp h
    simp [value,hm,mul_comm]
  · rw [List.take_of_length_le (by omega),List.getElem?_eq_none (by omega)]
    simp

def reduce (m : List R) : List R → List R
  | [] => []
  | a::p => trim m (a :: reduce m p)

theorem len_reduce (m p : List R) : (reduce m p).length ≤ m.length := by
  cases p <;> simp [reduce,len_trim]

theorem val_reduce (x : R) (m p : List R) (h : monic x m=0) :
    value x (reduce m p) = value x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [reduce,val_trim x _ _ h (by simpa using len_reduce m p),value,ih,value]

end BitRace.PlusTrace.Batch
