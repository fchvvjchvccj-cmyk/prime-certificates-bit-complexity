import BitRace.Replay.Simulation
namespace BitRace.LiftK
/-- 甲栈上是已生成的证书，栈顶在先，随机带已经消耗完毕。 -/
def tailCode : Code 3 := fun i =>
  if i=0 then (4,false,fun x => match x with
    | none => 3
    | some false => 1
    | some true => 2)
  else if i=3 then (0,true,fun _ => 3)
  else (7,decide (i=2),fun _ => 0)

theorem flush (x a b o : Bits) (u : ℕ) :
    loop tailCode true u 0 x [] a b o =
      if 2*a.length+2≤u then some (true,o.reverse++a) else none := by
  induction a generalizing o u with
  | nil =>
    match u with
    | 0 => rw [loop_zero];simp
    | 1 => rw [loop_step];simp [tailCode,loop_zero]
    | t+2 => rw [loop_step];simp [tailCode,loop_step]
  | cons d a ih =>
    match u with
    | 0 => rw [loop_zero];simp
    | 1 => rw [loop_step];simp [tailCode,loop_zero]
    | t+2 =>
      have v : loop tailCode true (t+2) 0 x [] (d::a) b o =
          loop tailCode true t 0 x [] a b (d::o) := by
        cases d <;> rw [loop_step] <;> simp [tailCode,loop_step]
      rw [v,ih,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      have h : 2*(a.length+1)+2≤t+2 ↔ 2*a.length+2≤t := by omega
      simp only [h]
end BitRace.LiftK
