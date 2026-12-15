import RaceTurnProtocol

/-! 独立输出接口。制证已用完随机位，A 栈只有低位在前的待发字，B 栈任意。 -/
namespace BitRace.PlusTrace.Turn.Emit

structure Wired {k : ℕ} (P : Code k) (read stop : Fin (k+1)) (send : Bool → Fin (k+1)) : Prop where
  pop : P read = (4,false,fun v => match v with | none => stop | some d => send d)
  push : ∀ d, P (send d) = (7,d,fun _ => read)
  done : P stop = (0,true,fun _ => stop)

theorem fuel {k : ℕ} {P : Code k} {read stop : Fin (k+1)} {send : Bool → Fin (k+1)}
    (h : Wired P read stop send) (x a b o : Bits) (t : ℕ) :
    loop P true t read x [] a b o =
      if 2*a.length+2 ≤ t then some (true,o.reverse++a) else none := by
  induction a generalizing t o with
  | nil =>
    cases t with
    | zero => rfl
    | succ t =>
      rw [loop_step,h.pop]
      change loop P true t stop x [] [] b o = _
      cases t with
      | zero => rfl
      | succ t => rw [loop_step,h.done];simp
  | cons d a ih =>
    cases t with
    | zero => simp
    | succ t =>
      rw [loop_step,h.pop]
      change loop P true t (send d) x [] a b o = _
      cases t with
      | zero => rw [loop_zero,ite_eq_right (by simp)]
      | succ t =>
        rw [loop_step,h.push]
        change loop P true t read x [] a b (d::o) = _
        rw [ih,List.reverse_cons,List.append_assoc,List.length_cons]
        simp only [List.singleton_append,show 2*(a.length+1)+2≤t+1+1 ↔ 2*a.length+2≤t by omega]

def code : Code 3 := fun i => match i.val with
  | 0 => (4,false,fun v => match v with | none => 3 | some d => if d then 2 else 1)
  | 1 => (7,false,fun _ => 0)
  | 2 => (7,true,fun _ => 0)
  | _ => (0,true,fun _ => 3)

theorem wired : Wired code 0 3 (fun d => if d then 2 else 1) :=
  ⟨rfl,by intro d;cases d <;> rfl,rfl⟩

theorem output (x a b : Bits) :
    loop code true (2*a.length+2) 0 x [] a b []=some (true,a) ∧
    loop code true (2*a.length+1) 0 x [] a b []=none := by
  rw [fuel wired,fuel wired]
  simp

end BitRace.PlusTrace.Turn.Emit
