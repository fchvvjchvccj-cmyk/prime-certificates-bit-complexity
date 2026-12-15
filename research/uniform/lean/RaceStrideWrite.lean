import RaceStrideRead

/-! 在 B 栈恰为反序新字时，给 A 栈压入一条有界记录。出口交给调用者。 -/
namespace BitRace.PlusTrace.Turn.History

structure Store {k : ℕ} (P : Code k) (start read mark next : Fin (k+1))
    (put : Bool → Fin (k+1)) : Prop where
  init : P start=(3,true,fun _ => read)
  get : P read=(6,false,fun v => match v with | none => next | some d => put d)
  bit : ∀ d, P (put d)=(3,d,fun _ => mark)
  flag : P mark=(3,false,fun _ => read)

variable {k : ℕ} {P : Code k} {start read mark next : Fin (k+1)}
    {put : Bool → Fin (k+1)} (h : Store P start read mark next put)
include h

theorem insert (u z a o x : Bits) (t : ℕ) :
    loop P true (t+(3*x.length+2)) start u z a x.reverse o =
    loop P true t next u z (frame x++a) [] o := by
  have aux (v y : Bits) :
      loop P true (t+(3*v.length+1)) read u z (frame y++a) v o =
      loop P true t next u z (frame (v.reverse++y)++a) [] o := by
    induction v generalizing y with
    | nil =>
      rw [show 3*([ ] : Bits).length+1=1 by rfl,loop_step,h.get]
      rfl
    | cons d v ih =>
      rw [List.length_cons,show t+(3*(v.length+1)+1)=t+(3*v.length+1)+2+1 by omega,loop_step,h.get]
      change loop P true (t+(3*v.length+1)+2) (put d) u z (frame y++a) v o=_
      rw [loop_step,h.bit]
      change loop P true (t+(3*v.length+1)+1) mark u z (d::(frame y++a)) v o=_
      rw [loop_step,h.flag,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih (d::y)
  rw [show t+(3*x.length+2)=t+(3*x.length+1)+1 by omega,loop_step,h.init]
  change loop P true (t+(3*x.length+1)) read u z (true::a) x.reverse o=_
  simpa only [List.length_reverse,List.reverse_reverse,List.append_nil,frame,List.singleton_append]
    using aux x.reverse []

omit h in
def writeCode : Code 5 := fun pc => match pc.val with
  | 0 => (3,true,fun _ => 1)
  | 1 => (6,false,fun v => match v with | none => 5 | some d => if d then 4 else 3)
  | 2 => (3,false,fun _ => 1)
  | 3 => (3,false,fun _ => 2)
  | 4 => (3,true,fun _ => 2)
  | _ => (0,false,fun _ => 5)

omit h in
theorem wired : Store writeCode 0 1 2 5 (fun d => if d then 4 else 3) :=
  ⟨rfl,rfl,by intro d;cases d <;> rfl,rfl⟩

omit h in
theorem ticket {n D l a : ℕ} {c : Solo.Job} (hn : 0<n) (hj : c.j=l*D)
    {A : List (ZMod n)} (hc : collect n c D l a=some A) (hd : 0<D)
    (hs : D≤n.size) (hv : Solo.Valid n c) (u : Bits) :
    letI : NeZero n := ⟨hn.ne'⟩
    let B := A.map fun x => Order.pack n.size x.val
    let t := fetchTime n.size l
    ∃ y : Bits, Order.verify n c.q c.j D y=true ∧
      loop readCode true t 0 u [] (tape B) (List.replicate l false) []=some (true,y) ∧
      loop readCode true (t-1) 0 u [] (tape B) (List.replicate l false) []=none
    := by
  let : NeZero n := ⟨hn.ne'⟩
  have hl := (count hc hd hv.pos).1
  let v := A[l]'hl
  have hy : A[l]?=some v := List.getElem?_eq_getElem hl
  let f := fun x : ZMod n => Order.pack n.size x.val
  have he : (A.map f)[l]?=some (f v) := by rw [List.getElem?_map,hy];rfl
  have hw : ∀ x ∈ A.map f, x.length=n.size := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
    exact Order.size _ _
  refine ⟨f v,?_,fetch u hw he⟩
  have hm : Order.make n c D a=some v.val := by
    rw [←draw_eq n c D l a hj,draw,dite_eq_left hn,hc]
    simp only [Option.bind_some,hy,Option.map_some]
  have hv' := Order.verified hv hd hs hm
  unfold f
  rw [Order.verify,Order.size,ite_eq_left rfl,
    Order.unpack ((ZMod.val_lt v).trans (Nat.lt_size_self n))]
  exact hv'

end BitRace.PlusTrace.Turn.History
