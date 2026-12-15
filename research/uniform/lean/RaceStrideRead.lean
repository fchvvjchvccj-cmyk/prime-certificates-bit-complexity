import RaceStrideIssue

/-! A 栈由带结束标记的记录组成，B 栈一元表示要跳过的记录数。 -/
namespace BitRace.PlusTrace.Turn.History

def frame : Bits → Bits
  | [] => [true]
  | d::x => false::d::frame x

def tape : List Bits → Bits
  | [] => []
  | x::xs => frame x ++ tape xs

theorem frame_size (x : Bits) : (frame x).length=2*x.length+1 := by
  induction x with
  | nil => rfl
  | cons d x ih => simp [frame,ih];omega

def readCode : Code 7 := fun pc => match pc.val with
  | 0 => (6,false,fun v => if v.isNone then 3 else 1)
  | 1 => (4,false,fun v => if v=some false then 2 else 0)
  | 2 => (4,false,fun _ => 1)
  | 3 => (4,false,fun v => if v=some false then 4 else 7)
  | 4 => (4,false,fun v => if v=some true then 6 else 5)
  | 5 => (7,false,fun _ => 3)
  | 6 => (7,true,fun _ => 3)
  | _ => (0,true,fun _ => 7)

theorem skip (x a b u : Bits) (t : ℕ) :
    loop readCode true (t+(2*x.length+1)) 1 u [] (frame x++a) b [] =
    loop readCode true t 0 u [] a b [] := by
  induction x with
  | nil =>
    rw [show 2*([ ] : Bits).length+1=1 by rfl,loop_step]
    rfl
  | cons d x ih =>
    rw [List.length_cons,show t+(2*(x.length+1)+1)=t+(2*x.length+1)+1+1 by omega,loop_step]
    change loop readCode true (t+(2*x.length+1)+1) 2 u [] (d::(frame x++a)) b [] = _
    rw [loop_step]
    exact ih

theorem emit (x a u o : Bits) :
    loop readCode true (3*x.length+2) 3 u [] (frame x++a) [] o =
      some (true,o.reverse++x) ∧
    loop readCode true (3*x.length+1) 3 u [] (frame x++a) [] o = none := by
  induction x generalizing o with
  | nil =>
    change loop readCode true (1+1) 3 u [] (true::a) [] o=_ ∧
      loop readCode true (0+1) 3 u [] (true::a) [] o=_
    rw [loop_step,loop_step readCode true 0,List.append_nil]
    change loop readCode true (0+1) 7 u [] a [] o=_ ∧ loop readCode true 0 7 u [] a [] o=_
    rw [loop_step]
    exact ⟨rfl,rfl⟩
  | cons d x ih =>
    have hh (t : ℕ) :
        loop readCode true (t+3) 3 u [] (frame (d::x)++a) [] o =
        loop readCode true t 3 u [] (frame x++a) [] (d::o) := by
      rw [loop_step]
      change loop readCode true (t+2) 4 u [] (d::(frame x++a)) [] o=_
      rw [loop_step]
      cases d
      · change loop readCode true (t+1) 5 u [] (frame x++a) [] o=_
        rw [loop_step];rfl
      · change loop readCode true (t+1) 6 u [] (frame x++a) [] o=_
        rw [loop_step];rfl
    rw [List.length_cons,show 3*(x.length+1)+2=3*x.length+2+3 by omega,
      show 3*(x.length+1)+1=3*x.length+1+3 by omega,hh,hh]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (d::o)

def fetchTime (b l : ℕ) := l*(2*b+2)+3*b+3

theorem fetch (u : Bits) {A : List Bits} {b l : ℕ} {y : Bits}
    (width : ∀ x ∈ A, x.length=b) (hy : A[l]?=some y) :
    loop readCode true (fetchTime b l) 0 u [] (tape A) (List.replicate l false) []=some (true,y) ∧
    loop readCode true (fetchTime b l-1) 0 u [] (tape A) (List.replicate l false) []=none := by
  induction l generalizing A with
  | zero =>
    cases A with
    | nil => simp at hy
    | cons x xs =>
      simp at hy
      subst x
      rw [show fetchTime b 0=3*b+2+1 by simp [fetchTime],
        show 3*b+2+1-1=3*b+1+1 by omega,loop_step,loop_step readCode true (3*b+1)]
      have hh := emit y (tape xs) u []
      rw [width y (by simp)] at hh
      exact hh
  | succ l ih =>
    cases A with
    | nil => simp at hy
    | cons x xs =>
      have hx := width x (by simp)
      have hh (t : ℕ) :
          loop readCode true (t+(2*b+1)+1) 0 u [] (tape (x::xs)) (List.replicate (l+1) false) []=
          loop readCode true t 0 u [] (tape xs) (List.replicate l false) [] := by
        rw [loop_step,List.replicate_succ]
        exact hx ▸ skip x (tape xs) (List.replicate l false) u t
      have he : fetchTime b (l+1)=fetchTime b l+(2*b+1)+1 := by
        unfold fetchTime;rw [Nat.succ_mul];omega
      have hp : 0<fetchTime b l := by unfold fetchTime;omega
      rw [he,show fetchTime b l+(2*b+1)+1-1=fetchTime b l-1+(2*b+1)+1 by omega,hh,hh]
      exact ih (fun v hv => width v (by simp [hv])) (by simpa using hy)

end BitRace.PlusTrace.Turn.History
