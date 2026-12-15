import tools.e3.TwinRow
namespace BitRace.Replay.Composite.TwinTape
open Columns Clock
noncomputable section
set_option exponentiation.threshold 16384
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 2000000

inductive Mode where
  | init (useD : Bool)
  | jac (useD : Bool) (m : Action)
  | mont (xi : I)
  deriving Fintype

structure Link where
  prev : Cell := {}
  c : I := small 0
  d : I := small 0
  borrow : I := small 0
  next : I := small 0
  need : Bool := false
  last : Bool := false
  deriving Fintype

structure Work where
  mode : Mode
  link : Link := {}
  pos : Summary := empty
  neg : Summary := empty
  active : Bool := false
  seen : Bool := false
  done : Bool := false
  check : Bool := false
  diff : Bool := false
  deriving Fintype

def beginAt (d : Bool) : Work := {mode:=.init d,link:={c:=small 4}}

def initRow (s : Work) (v : Cell) (useD : Bool) : Work × Cell :=
  let r := s.link
  let a := v.z.val+r.c.val
  let u := if useD then small (a%B) else v.x
  let l := {r with c:=small (a/B),prev:={v with u:=u,y:=v.n,token:=v.first}}
  (if v.hole then s else {s with link:=l,pos:=sample s.pos u.val v.n.val},r.prev)

def stepJac (s : Work) (v : Cell) (m : Action) : Work × Cell :=
  let r := s.link
  let comb := fun (a b c : I) =>
    if v.hole then c.val - (if m.minus then a.val else 0)
    else a.val*v.u.val+b.val*v.y.val+c.val
  let e := comb m.a m.b r.c
  let f := comb m.c m.d r.d
  let t := m.den.val
  let u := r.prev.u.val+(e%t)*(B/t)
  let y := r.prev.y.val+(f%t)*(B/t)
  let out := {r.prev with u:=small u,y:=small y}
  let prev := {v with u:=small (e%B/t),y:=small (f%B/t)}
  let c := if v.hole then e else e/B
  let l := {r with prev:=prev,c:=small c,d:=small (f/B),borrow:=small (if v.first then 0 else (r.borrow.val-u)/B)}
  let p := if v.first then s.pos else sample s.pos u y
  let n := if v.first then s.neg else sample s.neg ((r.borrow.val-u)%B) y
  ({s with pos:=p,neg:=n,link:=l,diff:=s.diff || (!v.first && decide (y≠r.prev.n.val))},out)

/-- 逆元只在固定字宽中求取。 -/
def cancel (n a : ℤ) : ℤ :=
  let v : ZMod (2^K) := -(a:ZMod (2^K))*(n:ZMod (2^K))⁻¹
  v.val

def stepMont (s : Work) (v : Cell) (xi : I) : Work × Cell :=
  let r := s.link
  if v.hole then (s,{r.prev with z:=r.c}) else
  let b := v.z.val+xi.val*v.x.val
  let q := if v.first then cancel v.n.val b else r.d.val
  let t := b+q*v.n.val+r.c.val
  let l : Link := {prev:={v with token:=r.need},c:=small (t/B),d:=small q,next:=if r.need then v.x else r.next,need:=v.token,last:=r.last || (v.last && v.token)}
  ({s with link:=l},{r.prev with z:=small (t%B)})

def visit (s : Work) (v : Cell) : Work × Cell :=
  if s.done || !(s.active || v.first) then (s,v) else
  let (z,w) := match s.mode with
    | .init d => initRow s v d
    | .jac _ m => stepJac s v m
    | .mont a => stepMont s v a
  let out : Cell := if v.first then {hole:=true} else
    {w with first:= !s.seen,hole:=false,present:=true}
  ({z with active:=true,seen:=s.seen || !v.first,done:=v.hole},out)

inductive Phase where
  | load (s : Move)
  | get (x : I)
  | work (s : Work)
  deriving Fintype

abbrev State := Phase × Cell

def row (p : Phase) (v : Cell) : Phase × Cell :=
  match p with
  | .load u => let (z,w) := move u v; (.load z,w)
  | .get x => (.get (if v.first then v.x else x),v)
  | .work s => let (z,w) := visit s v; (.work z,w)

def endJac (split check diff d : Bool) (s : Summary) (sign : I) (minus : Bool) : Bool ⊕ Phase :=
  if s.nz then .inr (.work {mode:=.jac d (action s sign minus),check:=check})
  else if check then .inl (!(s.big && diff))
  else if s.big then .inl false
  else if d then
    if split && decide (sign.val = -1) then .inr (.work {mode:=.init true,link:={c:=small 1},check:=true})
    else .inl (decide (sign.val = -1))
  else .inr (.get (small 0))

def finish (split : Bool) (p : Phase) : Bool ⊕ Phase :=
  match p with
  | .load s => if s.saved.present then .inr (.load {start:=false,cmp:=s.cmp,carry:=s.saved})
               else if s.cmp.val=1 then .inr (.work (beginAt false)) else .inl false
  | .get x => .inr (.work {mode:=.mont x})
  | .work s => if !s.done then .inr (.work s) else
    match s.mode with
    | .init d => endJac split s.check false d s.pos (small 1) false
    | .mont _ => .inr (.work (if s.link.last then beginAt true else {mode:=.mont s.link.next}))
    | .jac d m =>
      let minus := decide (s.link.c.val<0)
      let neg := minus && decide (s.pos.ly.val%4=3)
      endJac split s.check s.diff d (if minus then s.neg else s.pos) (if neg then small (-m.sgn.val) else m.sgn) minus

def nextFor (split : Bool) (s : State) (_ : Bool) : Bool ⊕ State :=
  let (p,v) := match s.1 with
    | .load _ => s
    | _ => row s.1 s.2
  (finish split p).map id (fun q => (q,v))

def withGcd (split : Bool) (e : Book) : Core State wide where
  initial := (.load {},{hole:=true})
  f s r := let (q,v) := row s.1 (read (e.symm r)); ((q,s.2),e (write v))
  next := nextFor split

def core := withGcd false
def stronger := withGcd true

end
end BitRace.Replay.Composite.TwinTape
