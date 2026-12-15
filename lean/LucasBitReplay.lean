import BitRace.Replay.Core

/-! 两栈按位分界。低侧指令全部跳过，只记录进入高侧时的地址和副栈可见前缀，
在高侧按需记录外部读取。底下不准读取的副栈深度由 floor 给出。 -/
namespace BitRace.Replay.LucasBit
variable {S : Type} (P : S → Cmd S)

structure State (S : Type) where
  pc : S
  a : Bits
  b : Bits
  input : Bits
  coin : Bits

def next (u : State S) : State S :=
  match P u.pc with
  | .halt _ => u
  | .putA v j => { u with pc := j, a := v::u.a }
  | .getA j => { u with pc := j u.a.head?, a := u.a.tail }
  | .putB v j => { u with pc := j, b := v::u.b }
  | .getB j => { u with pc := j u.b.head?, b := u.b.tail }
  | .read j => { u with pc := j u.input.head?, input := u.input.tail }
  | .toss j => { u with pc := j (u.coin.headD false), coin := u.coin.tail }

theorem path {s : S} {x a b : Bits} {t : Tree} (h : Runs P s x a b t)
    (z : Bits) (hz : z ∈ t.leaves) :
    let u := (next P)^[t.time z-1] ⟨s,a,b,x,z⟩
    P u.pc = .halt (t.accept z) ∧ u.coin = [] := by
  induction h generalizing z with
  | halt h =>
    simp [Tree.leaves] at hz
    subst z
    simp [Tree.time,Tree.accept,h]
  | @toss s x a b j l r h _ _ ih il =>
    cases z with
    | nil => simp at hz
    | cons v z =>
      cases v
      · have pos := Tree.time_pos l z
        simp only [Tree.time,Tree.accept,Nat.add_sub_cancel]
        rw [show l.time z = (l.time z-1)+1 by omega,Function.iterate_succ_apply]
        simpa [next,h] using ih z (by simpa using hz)
      · have pos := Tree.time_pos r z
        simp only [Tree.time,Tree.accept,Nat.add_sub_cancel]
        rw [show r.time z = (r.time z-1)+1 by omega,Function.iterate_succ_apply]
        simpa [next,h] using il z (by simpa using hz)
  | @putA s x a b v j t h _ ih | @putB s x a b v j t h _ ih
  | @getA s x a b j t h _ ih | @getB s x a b j t h _ ih | @read s x a b j t h _ ih =>
    have pos := Tree.time_pos t z
    simp only [Tree.time,Tree.accept,Nat.add_sub_cancel]
    rw [show t.time z = (t.time z-1)+1 by omega,Function.iterate_succ_apply]
    simpa [next,h] using ih z hz

inductive Letter (S : Type) where
  | enter (pc : S) (visible : Bits)
  | external (v : Option Bool)

abbrev View (S : Type) := Bits × Option (S × Bits)
abbrev Tape (S : Type) := List (Letter S)
variable (h floor : ℕ)

def view (u : State S) : View S :=
  if u.a.length ≤ h then (u.a,some (u.pc,u.b.take (u.b.length-floor)))
  else (u.a.drop (u.a.length-h),none)

def step : View S × Tape S → View S × Tape S
  | ((a,none),.enter j b :: l) => ((a,some (j,b)),l)
  | ((a,some (s,b)),l) =>
    match P s with
    | .putA v j =>
      if a.length = h then ((a,none),l) else ((v::a,some (j,b)),l)
    | .getA j => ((a.tail,some (j a.head?,b)),l)
    | .putB v j => ((a,some (j,v::b)),l)
    | .getB j => ((a,some (j b.head?,b.tail)),l)
    | .read j => match l with
      | .external v :: r => ((a,some (j v,b)),r)
      | _ => ((a,none),[])
    | .toss j => match l with
      | .external (some v) :: r => ((a,some (j v,b)),r)
      | _ => ((a,none),[])
    | .halt _ => ((a,some (s,b)),l)
  | x => x

def Shows (u v : View S) (l : Tape S) :=
  ∀ r : Tape S, ∃ k : ℕ, (step P h)^[k] (u,l++r) = (v,r)

def msg (u : State S) : Tape S :=
  if u.a.length ≤ h then
    match P u.pc with
    | .read _ => [.external u.input.head?]
    | .toss _ => [.external (some (u.coin.headD false))]
    | _ => []
  else if (next P u).a.length ≤ h then
    [.enter (next P u).pc (u.b.take (u.b.length-floor))] else []

def Safe (u : State S) := u.a.length ≤ h → floor ≤ u.b.length

private theorem front (b : Bits) (hb : floor ≤ b.tail.length) :
    (b.take (b.length-floor)).head? = b.head? ∧
    (b.take (b.length-floor)).tail = b.tail.take (b.tail.length-floor) := by
  cases b with
  | nil => simp
  | cons x b =>
    simp at hb
    simp [show b.length+1-floor = (b.length-floor)+1 by omega]

theorem one (u : State S) (before : Safe h floor u) (after : Safe h floor (next P u)) :
    Shows P h (view h floor u) (view h floor (next P u)) (msg P h floor u) := by
  intro r
  rcases u with ⟨s,a,b,x,z⟩
  by_cases high : a.length ≤ h
  · have hb : floor ≤ b.length := before high
    refine ⟨1,?_⟩
    cases e : P s with
    | getB j =>
      have ok : floor ≤ b.tail.length := by simpa [Safe,next,e,high] using after
      obtain ⟨lo,tl⟩ := front floor b ok
      simp [step,view,msg,next,e,high,lo,tl]
    | putA v j =>
      by_cases eq : a.length = h
      · simp [step,view,msg,next,e,eq]
      · simp [step,view,msg,next,e,high,eq,show a.length+1 ≤ h by omega]
    | _ =>
      simp [step,view,msg,next,e,high,show a.length-1 ≤ h by omega,
        show b.length+1-floor = b.length-floor+1 by omega]
  · cases e : P s with
    | getA j =>
      cases a with
      | nil => simp at high
      | cons v a =>
        simp at high
        by_cases eq : a.length = h
        · refine ⟨1,?_⟩
          simp [step,view,msg,next,e,eq]
        · refine ⟨0,?_⟩
          simp [view,msg,next,e,show ¬a.length ≤ h by omega,
            show a.length+1-h = a.length-h+1 by omega]
          omega
    | putA v j =>
      refine ⟨0,?_⟩
      simp [view,msg,next,e,high,show a.length+1-h = a.length-h+1 by omega]
      omega
    | _ =>
      refine ⟨0,?_⟩
      simp [view,msg,next,e,high]

def log : ℕ → State S → Tape S
  | 0, _ => []
  | k+1, u => msg P h floor u ++ log k (next P u)

theorem run (u : State S) (k : ℕ)
    (safe : ∀ i ≤ k, Safe h floor ((next P)^[i] u)) :
    Shows P h (view h floor u) (view h floor ((next P)^[k] u)) (log P h floor k u) := by
  induction k generalizing u with
  | zero => exact fun r => ⟨0,rfl⟩
  | succ k ih =>
    intro r
    have safe' (i : ℕ) (hi : i ≤ k) : Safe h floor ((next P)^[i] (next P u)) :=
      safe (i+1) (by omega)
    obtain ⟨i,fi⟩ := one P h floor u (safe 0 (by omega)) (safe' 0 (by omega))
      (log P h floor k (next P u) ++ r)
    obtain ⟨j,fj⟩ := ih (next P u) safe' r
    exact ⟨j+i,by rw [log,List.append_assoc,Function.iterate_add_apply,fi,fj,
      Function.iterate_succ_apply]⟩

theorem unique {u : View S} {v w : Bits} {l : Tape S}
    (hv : Shows P h u (v,none) l) (hw : Shows P h u (w,none) l) : v = w := by
  obtain ⟨i,hi⟩ := hv []
  obtain ⟨j,hj⟩ := hw []
  have ev := Function.iterate_fixed (f := step P h) (x := ((v,none),[])) rfl j
  have ew := Function.iterate_fixed (f := step P h) (x := ((w,none),[])) rfl i
  have eq := congrArg (fun k => (step P h)^[k] (u,l++[])) (Nat.add_comm j i)
  rw [Function.iterate_add_apply,Function.iterate_add_apply,hi,hj,ev,ew] at eq
  exact congrArg (fun x => x.1.1) eq

noncomputable def decode (a : Bits) (l : Tape S) : Bits := by
  classical
  exact if e : ∃ v : Bits, Shows P h (a,none) (v,none) l then e.choose else []

/-- 真实树中可选任意完整叶，再选其中任意低侧到低侧的指令区间。
解码器接收旧高位和消息，不接收区间时长、两栈底或轨迹。 -/
theorem window {s : S} {x a b z : Bits} {t : Tree} (ok : Runs P s x a b t)
    (leaf : z ∈ t.leaves) (start len : ℕ) (fit : start+len ≤ t.time z-1)
    (u : State S) (atStart : u = (next P)^[start] ⟨s,a,b,x,z⟩)
    (low : h < u.a.length) (exit : h < ((next P)^[len] u).a.length)
    (safe : ∀ i ≤ len, Safe h floor ((next P)^[i] u)) :
    decode P h (u.a.drop (u.a.length-h)) (log P h floor len u) =
      ((next P)^[len] u).a.drop (((next P)^[len] u).a.length-h) ∧
    ∃ k, len+k = t.time z-1-start ∧
      P ((next P)^[k] ((next P)^[len] u)).pc = .halt (t.accept z) := by
  have hr := run P h floor u len safe
  rw [view,ite_eq_right (not_le.mpr low),view,ite_eq_right (not_le.mpr exit)] at hr
  constructor
  · unfold decode
    split
    next e => exact unique P h e.choose_spec hr
    next e => exact (e ⟨_,hr⟩).elim
  · refine ⟨t.time z-1-start-len,by omega,?_⟩
    rw [atStart,← Function.iterate_add_apply,← Function.iterate_add_apply,
      show t.time z-1-start-len+len+start = t.time z-1 by omega]
    exact (path P ok z leaf).1

end BitRace.Replay.LucasBit
