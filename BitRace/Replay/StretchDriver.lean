import BitRace.Replay.StretchLadder

/-! Fixed-control schedule for the geometric remainder ladder.
The low-first, terminated binary key is moved from stack A to stack B.
Each arithmetic callback sees the payload in A and the remaining
key bits in B. It must leave the as-yet-unconsumed suffix unchanged. -/
namespace BitRace.PowerClass.Stretch.Sparse.Drive
open Polynomial Replay

inductive PC where
  | start | take | fetch | push (v : Bool) | mark | call | select
  deriving Fintype

variable {S : Type} {C : S → Cmd S}
    {entry : PC → S} {work : Bool → S} {stop : S}
    {w a b : Bits} {tree : Tree}

def instr (ι : PC → S) (f : Bool → S) (go : S) : PC → Cmd S
  | .start => .putB false (ι .take)
  | .take => .getA fun o => if o.getD false then ι .fetch else ι .call
  | .fetch => .getA fun o => ι (.push (o.getD false))
  | .push v => .putB v (ι .mark)
  | .mark => .putB true (ι .take)
  | .call => .getB fun o => if o.getD false then ι .select else go
  | .select => .getB fun o => f (o.getD false)

def Linked (L : S → Cmd S) (ι : PC → S) (f : Bool → S) (go : S) : Prop :=
  ∀ q, L (ι q) = instr ι f go q

def put (xs tail : Bits) := word xs ++ tail

theorem put_cons (x : Bool) (xs tail : Bits) :
    put (x::xs) tail = true::x::put xs tail := rfl

theorem transfer (link : Linked C entry work stop) (key : Bits)
    (r : Runs C (entry .call) w a (put key.reverse b) tree) :
    Runs C (entry .start) w (put key a) b (timed (4*key.length+2) tree) := by
  have sweep (s : Bits) {t : Bits}
      (u : Runs C (entry .call) w a (put (s.reverse ++ t) b) tree) :
      Runs C (entry .take) w (put s a) (put t b) (timed (4*s.length+1) tree) := by
    induction s generalizing t with
    | nil =>
      simp only [List.reverse_nil,List.nil_append] at u
      exact .getA (by rw [link,instr]) u
    | cons x xs ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append] at u
      have v := ih (t:=x::t) u
      rw [List.length_cons,show 4*(xs.length+1)+1=4*xs.length+1+1+1+1+1 by omega,
        timed_succ,timed_succ,timed_succ,timed_succ]
      refine .getA (by rw [link,instr]) ?_
      change Runs C (entry .fetch) w (x::put xs a) (put t b) _
      refine .getA (by rw [link,instr]) ?_
      change Runs C (entry (.push x)) w (put xs a) (put t b) _
      exact .putB (by rw [link,instr]) (.putB (by rw [link,instr]) v)
  rw [show 4*key.length+2=4*key.length+1+1 by omega,timed_succ]
  exact .putB (by rw [link,instr]) (sweep key (t:=[]) (by rw [List.append_nil];exact r))

variable {A : Type} {render : A → Bits} {act : A → Bool → A} {fee : A → Bool → ℕ}

def Call (L : S → Cmd S) (ι : PC → S) (f : Bool → S)
    (R : A → Bits) (op : A → Bool → A) (cost : A → Bool → ℕ) :=
  ∀ (v : A) (bit : Bool) (x a b : Bits) (t : Tree),
    Runs L (ι .call) x (R (op v bit) ++ a) b t →
      Runs L (f bit) x (R v ++ a) b (timed (cost v bit) t)

def spent (op : A → Bool → A) (cost : A → Bool → ℕ) : Bits → A → ℕ
  | [], _ => 0
  | x::xs, v => cost v x + spent op cost xs (op v x)

theorem walk (link : Linked C entry work stop) (job : Call C entry work render act fee)
    (xs : Bits) (v : A)
    (r : Runs C stop w (render (xs.foldl act v) ++ a) b tree) :
    Runs C (entry .call) w (render v ++ a) (put xs b)
      (timed (2*xs.length+1+spent act fee xs v) tree) := by
  induction xs generalizing v with
  | nil => exact .getB (by rw [link,instr]) r
  | cons x xs ih =>
    have next := job v x w a (put xs b) _ (ih (act v x) r)
    rw [← timed_add] at next
    rw [List.length_cons,spent,
      show 2*(xs.length+1)+1+(fee v x+spent act fee xs (act v x))=
        fee v x+(2*xs.length+1+spent act fee xs (act v x))+1+1 by omega,
      timed_succ,timed_succ]
    refine .getB (by rw [link,instr]) ?_
    change Runs C (entry .select) w (render v ++ a) (x::put xs b) _
    exact .getB (by rw [link,instr]) next

theorem machine (link : Linked C entry work stop) (job : Call C entry work render act fee)
    (key : Bits) (v : A)
    (r : Runs C stop w (render (key.reverse.foldl act v) ++ a) b tree) :
    Runs C (entry .start) w (put key (render v ++ a)) b
      (timed (6*key.length+3+spent act fee key.reverse v) tree) := by
  have t := transfer link key (walk link job key.reverse v r)
  rw [← timed_add,List.length_reverse,show
    4*key.length+2+(2*key.length+1+spent act fee key.reverse v) =
      6*key.length+3+spent act fee key.reverse v by omega] at t
  exact t

variable {D : Type} [CommRing D]

noncomputable def jump (P v : D[X]) (b : Bool) := appendBit b v %ₘ P

theorem reverse_key (P : D[X]) (key : Bits) :
    key.reverse.foldl (jump P) (1 %ₘ P) = ladder P key := by
  induction key with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    rfl

end BitRace.PowerClass.Stretch.Sparse.Drive

/-! The same clock works on the old degree-nine hits. These are local
hits only, including the explicit composite controls from the earlier
batch. No conclusion of primality is drawn. -/
namespace BitRace.PowerClass.Stretch.Sparse
open Nineteen

def key19 : Bits := [true,true,false,false]

theorem bounded19 {K J x n : ℕ} {j : Slot} [NeZero n] [Nontrivial (ZMod n)]
    (fit : n < (2^K)^J) (odd : Odd n)
    (hit : Mux.inspect K J n x j = .restricted) :
    ∃ p, read n p=normalize n (extract K J n) (left (extract K J n)) ∧
      width p = 10 ∧ slots p ≤ 10 ∧ Clean n p ∧
      ladder (read n p) key19 = 0 ∧
      Nat.gcd (width p-1) (Nat.totient 19) ∣ orderOf (n : Slot) ∧
      4*(packet p).length+2 ≤ 80*(5+n.size)+2 := by
  let : Fact (nat key19).Prime := ⟨by change Nat.Prime 19; decide⟩
  have ok := Mux.degree_cut fit odd hit
  obtain ⟨p,r,c,g,a,tested,clock⟩ := fit_cut key19 ok.1.1
    ⟨_,ok.1.2.2.symm⟩
  have sz : width p=10 := a.trans (congrArg Nat.succ ok.2.2.1)
  have slots := (max_slots p).trans_eq sz
  refine ⟨p,r,sz,slots,c,tested,?_,?_⟩
  · rw [a,Nat.add_sub_cancel]
    exact ok.2.1
  · rw [← g,show (nat key19).size=5 by decide] at clock
    refine clock.trans (Nat.add_le_add_right ?_ 2)
    exact (Nat.mul_le_mul_left _ slots).trans_eq (by ring)

end BitRace.PowerClass.Stretch.Sparse
