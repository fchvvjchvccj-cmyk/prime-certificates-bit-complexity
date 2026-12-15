import tools.e3.StrideCell

/-! 对同一串同时处理各段长度和段数。每次往返把所有活动数量整除 256。 -/
namespace BitRace.Replay.Composite.Stride

open Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}

structure Summary where
  ref : Option Digit
  ok : Bool
  more : Bool
  deriving Fintype

def fresh : Summary := ⟨none,true,false⟩
def record (q : Summary) (s : Counter) : Summary :=
  let a := q.ref.getD s.1
  ⟨some a,q.ok && decide (s.1.val=a.val),q.more || s.2⟩
def collect (q : Summary) (gs : List ℕ) :=
  gs.foldl (fun y a => record y (tag a)) q

abbrev Cursor := Summary × Counter × Counter

def start : Cursor := (fresh,tag 0,tag 0)
def pulse (q : Cursor) (b v : Bool) : Cursor × Column 2 :=
  if b then
    let a := tick q.2.2 v
    ((record q.1 q.2.1,tag 0,a.1),col true a.2)
  else
    let a := tick q.2.1 v
    ((q.1,a.1,q.2.2),col false a.2)

def action : Rule Cursor 2 :=
  fun q c => pulse q c.val.head! c.val[1]!

theorem block (q : Summary) (t g : ℕ) (w : Bits) (tail : List (Column 2)) :
    walk action (q,tag g,tag t) (w.map (col false) ++ tail) =
      let r := walk action (q,tag (g+weigh w),tag t) tail
      (r.1,(thin g w).map (col false) ++ r.2) := by
  induction w generalizing g with
  | nil => simp [weigh,thin]
  | cons v w ih =>
    have step : action (q,tag g,tag t) (col false v) =
        ((q,tag (add g v),tag t),col false (tick (tag g) v).2) := by
      rw [← (tick_eq g v).1];rfl
    have wt : g+weigh (v::w) = add g v+weigh w := by
      cases v <;> simp [weigh,add]; omega
    simp only [List.map_cons,List.cons_append,walk,step,thin,wt,ih]

theorem traverse (q : Summary) (t : ℕ) (xs : Rows) :
    walk action (q,tag 0,tag t) (tape xs) =
      ((collect q (lens xs),tag 0,tag (t+marks xs)),tape (reduce t xs)) := by
  induction xs generalizing q t with
  | nil => simp [walk,tape,collect,lens,marks,weigh,reduce]
  | cons row ys ih =>
    obtain ⟨w,v⟩ := row
    have wt : t+marks ((w,v)::ys) = add t v + marks ys := by
      cases v <;> simp [marks,weigh,add]; omega
    have step : action (q,tag (weigh w),tag t) (col true v) =
        ((record q (tag (weigh w)),tag 0,tag (add t v)),col true (tick (tag t) v).2) := by
      rw [← (tick_eq t v).1];rfl
    have unfoldTape (u : Bits) (b : Bool) (ys : Rows) :
        tape ((u,b)::ys) = u.map (col false) ++ col true b :: tape ys := by
      simp [tape,data]
    rw [wt,unfoldTape,block]
    simp only [zero_add,walk,step,ih,reduce,unfoldTape]
    rfl

theorem travel (xs : Rows) :
    both (act action) start (tape xs) =
      ((collect fresh (lens xs),tag 0,tag (marks xs)),tape (reduce 0 xs)) := by
  simp only [both,walk_back,Sweep.flip_flip]
  change walk action (fresh,tag 0,tag 0) (tape xs) = _
  rw [traverse,zero_add]

end BitRace.Replay.Composite.Stride
