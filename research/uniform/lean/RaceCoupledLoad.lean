import RaceCoupledClock

/-! 在已有输入读指令和装列之间读取随机位。此后才抽独立截止字。 -/
namespace BitRace.Replay.Composite.Clock.Seeded
open Columns
variable {Q : Type}
abbrev Buffer := Buf 16384
abbrev Codec := Bits → Bits → Row wide
abbrev Select := ℕ → Bool

noncomputable section
inductive PC (Q : Type)
  | rd (v z : Buffer)
  | coin (v z : Buffer) (d : Bool)
  | wr (done : Bool) (u : Buf (wide+1))
  | old (p : Place Q wide)
  deriving Fintype
end

variable (P : Core Q wide) (enc : Codec) (sel : Select)

def send (done : Bool) (u : Bits) : PC Q :=
  if h : u≠[] ∧ u.length≤wide+1 then .wr done ⟨u,h.2⟩
  else if done then .old (enter P 12 0) else .rd (blank _) (blank _)

def push (done : Bool) (x : Row wide) := send P done (tag true x).val.reverse

def add (v z : Buffer) (d c : Bool) : PC Q :=
  if h : v.val.length+1<16384 ∧ z.val.length+1<16384 then
    .rd ⟨d::v.val,h.1.le⟩ ⟨c::z.val,h.2.le⟩
  else push P false (enc (d::v.val) (c::z.val))

def read (v z : Buffer) : Option Bool → PC Q
  | none => push P true (enc v.val z.val)
  | some d => if sel v.val.length then .coin v z d else add P enc v z d false

def code : PC Q → Cmd (PC Q)
  | .rd v z => .read (read P enc sel v z)
  | .coin v z d => .toss (add P enc v z d)
  | .wr done u => .putA (u.val.head?.getD false) (send P done u.val.tail)
  | .old p => Third.mapCmd .old (program P (fun v => enc v []) p)

def feed (v z : Bits) (xs : List (Row wide)) : Bits → Tree
  | [] => .tick (pad (wide+1) (draw (body P (enc v z::xs)) 12 0))
  | d::u =>
    let f := fun c => if v.length+1<16384 then feed (d::v) (c::z) xs u
      else pad (wide+1) (feed [] [] (enc (d::v) (c::z)::xs) u)
    .tick (if sel v.length then .fork (f false) (f true) else f false)

theorem put (done : Bool) (u x a : Bits) (hu : u.length≤wide+1) {t : Tree}
    (r : Runs (code P enc sel) (send P done []) x (u.reverse++a) [] t) :
    Runs (code P enc sel) (send P done u) x a [] (pad u.length t) := by
  induction u generalizing a with
  | nil => simpa [pad] using r
  | cons d u ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,send,dite_eq_left ⟨List.cons_ne_nil _ _,hu⟩,pad,Function.iterate_succ_apply']
    exact .putA rfl (ih _ (by simp at hu;omega) r)

theorem row (done : Bool) (x : Row wide) (u : Bits) (xs : List (Row wide)) {t : Tree}
    (r : Runs (code P enc sel)
      (if done then .old (enter P 12 0) else .rd (blank _) (blank _)) u (packed (x::xs)) [] t) :
    Runs (code P enc sel) (push P done x) u (packed xs) [] (pad (wide+1) t) := by
  have a := put P enc sel done (tag true x).val.reverse u (packed xs)
    (by simp [(tag true x).property]) (t:=t) (by
      rw [List.reverse_reverse,send,dite_eq_right (by simp)]
      exact r)
  rwa [List.length_reverse,(tag true x).property] at a

theorem load (v z u : Bits) (xs : List (Row wide)) (hv : v.length<16384) (hz : z.length=v.length) :
    Runs (code P enc sel) (.rd ⟨v,hv.le⟩ ⟨z,by omega⟩) u (packed xs) [] (feed P enc sel v z xs u) := by
  induction u generalizing v z xs with
  | nil =>
    rw [feed]
    refine .read (j:=read P enc sel ⟨v,hv.le⟩ ⟨z,by omega⟩) rfl ?_
    apply row P enc sel true (enc v z) [] xs
    exact Third.embed PC.old (fun _ => rfl)
      (choose P (fun w => enc w []) (enc v z::xs) (by simp) 12 0 le_rfl (by decide))
  | cons d u ih =>
    let f := fun c => if v.length+1<16384 then feed P enc sel (d::v) (c::z) xs u
      else pad (wide+1) (feed P enc sel [] [] (enc (d::v) (c::z)::xs) u)
    let V : Buffer := ⟨v,hv.le⟩
    let Z : Buffer := ⟨z,by omega⟩
    have next (c : Bool) : Runs (code P enc sel) (add P enc V Z d c) u (packed xs) [] (f c) := by
      unfold f add V Z
      dsimp
      by_cases e : v.length+1<16384
      · rw [dite_eq_left ⟨e,by omega⟩,ite_eq_left e]
        exact ih (d::v) (c::z) xs e (by simp [hz])
      · rw [dite_eq_right (fun h => e h.1),ite_eq_right e]
        exact row P enc sel false _ u xs (ih [] [] _ (by simp) rfl)
    rw [feed]
    refine .read (j:=read P enc sel V Z) rfl ?_
    change Runs _ (if sel v.length then PC.coin V Z d else add P enc V Z d false) u _ _
      (if sel v.length then Tree.fork (f false) (f true) else f false)
    cases sel v.length
    · exact next false
    · exact .toss rfl (next false) (next true)

def plan : Plan (PC Q) where
  K := code P enc sel
  start := .rd ⟨[true],by decide⟩ ⟨[false],by decide⟩
  tree n := feed P enc sel [true] [false] [] n.bits
  runs n := load P enc sel [true] [false] n.bits [] (by decide) rfl

end BitRace.Replay.Composite.Clock.Seeded
