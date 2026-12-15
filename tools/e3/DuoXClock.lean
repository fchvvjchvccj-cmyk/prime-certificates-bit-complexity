import tools.e3.TwinSeed

namespace BitRace.Replay.Composite.DualTime
open Columns Clock TwinTape
noncomputable section
set_option exponentiation.threshold 16384
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 2000000

inductive Job where
  | sq (odd : Bool)
  | mul
  | decode
  deriving Fintype

inductive Op where
  | shift (start : Bool) (found : Bool)
  | prep (j : Job)
  | mont (j : Job) (xi : I)
  | check
  deriving Fintype

structure Reg where
  op : Op
  link : Link := {}
  hit : Bool := false
  bad : Bool := false
  active : Bool := false
  seen : Bool := false
  done : Bool := false
  deriving Fintype

/-- 首次移位拆出普通底数。以后每趟取最高位，最后的奇数低位不进入指数。 -/
def shift (s : Reg) (v : Cell) (start : Bool) : Reg × Cell :=
  let r := s.link
  if v.hole then (s,r.prev) else
  let a := 2*(if start then v.n.val else v.u.val)+r.c.val
  let z := v.z.val+r.d.val
  let base := if start then small (z%B) else v.a
  let y := if start then base else v.z
  let p := {v with a:=base,u:=small (a%B),y:=y,z:=y}
  let l := {r with c:=small (a/B),d:=small (z/B),prev:=p}
  ({s with hit:=s.hit || decide (a%B ≠ 0),link:=l},r.prev)

def setupJob (s : Reg) (v : Cell) : Reg × Cell :=
  let r := s.link
  if v.hole then (s,r.prev) else
  let l := {r with prev:={v with token:=v.first,y:=v.z,z:=small 0},next:=if v.first then v.z else r.next}
  ({s with link:=l},r.prev)

/-- 乘数来自旧累积量，逐字送入。被乘数按平方、乘底和反缩放三种情况选取。 -/
def mont (s : Reg) (v : Cell) (j : Job) (xi : I) : Reg × Cell :=
  let r := s.link
  if v.hole then (s,{r.prev with z:=r.c}) else
  let m := match j with
    | .sq _ => v.y.val
    | .mul => v.a.val
    | .decode => if v.first then 1 else 0
  let b := v.z.val+xi.val*m
  let q := if v.first then cancel v.n.val b else r.d.val
  let t := b+q*v.n.val+r.c.val
  let l : Link := {prev:={v with token:=r.need},c:=small (t/B),d:=small q,next:=if r.need then v.y else r.next,need:=v.token,last:=r.last || (v.last && v.token)}
  ({s with link:=l},{r.prev with z:=small (t%B)})

def check (s : Reg) (v : Cell) : Reg × Cell :=
  let r := s.link
  if v.hole then (s,r.prev) else
  let a := v.z.val+r.c.val-v.n.val
  let b := v.z.val+r.d.val-2*v.n.val
  let l := {r with prev:=v,c:=small (a/B),d:=small (b/B)}
  ({s with link:=l,hit:=s.hit || decide (a%B ≠ 0),bad:=s.bad || decide (b%B ≠ 0)},r.prev)

def rotate (s : Reg) (v : Cell) : Reg × Cell :=
  if s.done || !(s.active || v.first) then (s,v) else
  let (t,w) := match s.op with
    | .shift a _ => shift s v a
    | .prep _ => setupJob s v
    | .mont j x => mont s v j x
    | .check => check s v
  let out : Cell := if v.first then {hole:=true} else
    {w with first:= !s.seen,hole:=false,present:=true}
  ({t with active:=true,seen:=s.seen || !v.first,done:=v.hole},out)

def advance (s : Reg) : Bool ⊕ Reg :=
  if !s.done then .inr s else
  let r := s.link
  match s.op with
  | .shift _ found =>
    if !s.hit then
      if found && decide (r.c.val=1) then .inr {op:=.prep .decode} else .inl false
    else if !found then .inr {op:=.shift false (decide (r.c.val=1))}
    else .inr {op:=.prep (.sq (decide (r.c.val=1)))}
  | .prep j => .inr {op:=.mont j r.next}
  | .mont j _ =>
    if !r.last then .inr {op:=.mont j r.next} else
    match j with
    | .sq true => .inr {op:=.prep .mul}
    | .decode => .inr {op:=.check,link:={c:=small 1,d:=small 1}}
    | _ => .inr {op:=.shift false true}
  | .check => .inl ((!s.hit && decide (r.c.val=0)) || (!s.bad && decide (r.d.val=0)))

abbrev Q := State ⊕ (Reg × Cell)
def scan (e : Book) (s : Q) (r : Row wide) : Q × Row wide :=
  match s with
  | .inl a => let (t,x) := (core e).f a r; (.inl t,x)
  | .inr (a,b) => let (t,x) := rotate a (read (e.symm r)); (.inr (t,b),e (write x))

def after (s : Q) (_ : Bool) : Bool ⊕ Q :=
  match s with
  | .inl a =>
    let (p,v) := match a.1 with
      | .load _ => a
      | _ => row a.1 a.2
    match TwinTape.finish false p with
    | .inl true => .inr (.inr ({op:=.shift true false,link:={d:=small 4}},v))
    | .inl false => .inl false
    | .inr q => .inr (.inl (q,v))
  | .inr (a,b) =>
    let (t,x) := rotate a b
    (advance t).map id (fun q => .inr (q,x))

def stage (e : Book) : Core Q wide where
  initial := .inl (core e).initial
  f := scan e
  next := after

def pair (e : Book) := Seeded.plan (stage e) (enc e) every

theorem timed (e : Book) :
    ∃ k, ∃ a : Addr (Seeded.PC Q) ≃ Fin (k+1), a (active (pair e).start)=0 ∧
      ∀ n : ℕ, 2097152 ≤ n.size → ∀ c, ((pair e).machine a).v n c < CM.V n.size := by
  obtain ⟨k,a,z,_,_,v⟩ := Seeded.timed (stage e) (enc e) every
  exact ⟨k,a,z,v⟩

theorem excess {b N : ℕ} (hb : 2097152 ≤ b) (hn : 0<N) :
    288*N < (b-2)*N := by
  exact Nat.mul_lt_mul_of_pos_right (by omega) hn

end
end BitRace.Replay.Composite.DualTime
