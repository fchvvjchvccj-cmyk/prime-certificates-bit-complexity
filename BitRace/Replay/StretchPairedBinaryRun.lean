import BitRace.Replay.StretchPairedAtlas

/-!
A concrete arbitrary-base power engine on the private two stacks. A holds
the ordinary residue frame, B holds marked exponent bits most significant
first, and both tails are preserved. The marker protocol follows the EF18
sparse driver at R0006. Here each call is the actual EF44 product and
the entire code is restricted by the EF49 lens. Seeding, making the key
and the caller after the return are separate charges.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.BinaryRun

open Replay Gearbox

variable {K J n : ℕ} {S : Type} {C : S → Cmd S} {exit : S}
  {w p t : Bits} {tree : Tree} {e : Wire K}

abbrev Body (A : Type) := Bool ⊕ (Option Bool × A)
abbrev Place (K : ℕ) := Body (Lathe.Place K)
abbrev Small (K : ℕ) := Body (Refit.Site K)

def port (K : ℕ) (d : Option Bool) : Place K := .inr (d,Lathe.port K true)

def after (K : ℕ) (d : Option Bool) : Place K :=
  if d=some true then port K none else .inl false

def instr (e : Wire K) (f : Place K → S) (done : S) : Place K → Cmd S
  | .inl false => .getB fun o => if o.getD false then f (.inl true) else done
  | .inl true => .getB fun o => f (port K (some (o.getD false)))
  | .inr (d,i) => Lathe.code e d.isSome (fun j => f (.inr (d,j))) (f (after K d)) i

def Linked (C : S → Cmd S) (e : Wire K) (f : Place K → S) (done : S) :=
  ∀ i, C (f i)=instr e f done i

def tape : Bits → Bits → Bits
  | [],t => false::t
  | b::bs,t => true::b::tape bs t

def count (s : Bits) := s.length+s.count true
def fee (K J : ℕ) (s : Bits) := 2*s.length+1+count s*Lathe.cost K J

theorem skip (s : Bits) : fee K J (false::s)=Lathe.cost K J+fee K J s+1+1 := by
  rw [fee,fee,count,count,List.length_cons,List.count_cons_of_ne (by decide : false≠true)]
  ring

theorem add (s : Bits) :
    fee K J (true::s)=Lathe.cost K J+(Lathe.cost K J+fee K J s)+1+1 := by
  rw [fee,fee,count,count,List.length_cons,List.count_cons_self]
  ring

def update (y x : ZMod n) (b : Bool) := if b then x*x*y else x*x

theorem raises (y : ZMod n) (v : ℕ) :
    v.bits.reverse.foldl (update y) 1 = y^v := by
  induction v using Nat.binaryRec' with
  | zero => exact (pow_zero _).symm
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h,List.reverse_cons,List.foldl_append,ih,
      List.foldl_cons,List.foldl_nil]
    cases b with
    | false => rw [Nat.bit_false_apply,Nat.mul_comm 2,pow_mul,sq]; rfl
    | true => rw [Nat.bit_true_apply,pow_succ,Nat.mul_comm 2,pow_mul,sq]; rfl

variable [NeZero n] {f : Place K → S}

theorem call (link : Linked C e f exit) (hk : 0<K) (pos : 0<J)
    (fit : n<(2^K)^J) (d : Option Bool) (x y : ZMod n)
    (out : Runs C (f (after K d)) w
      (stack (Sextet.row e J (if d.isSome then x*x else x*y) y) p) t tree) :
    Runs C (f (port K d)) w (stack (Sextet.row e J x y) p) t
      (timed (Lathe.cost K J) tree) := by
  have linked : Lathe.Linked C e d.isSome (fun i => f (.inr (d,i))) (f (after K d)) :=
    fun i => link (.inr (d,i))
  apply Lathe.run linked hk pos (ZMod.val_lt x) (ZMod.val_lt y) fit
  cases d with
  | none =>
    change Runs C _ w (stack (Sextet.row e J (x*y) y) p) t tree at out
    rw [Sextet.row,ZMod.val_mul] at out
    exact out
  | some bit =>
    change Runs C _ w (stack (Sextet.row e J (x*x) y) p) t tree at out
    rw [Sextet.row,ZMod.val_mul] at out
    exact out

theorem drive (link : Linked C e f exit) (hk : 0<K) (pos : 0<J)
    (fit : n<(2^K)^J) (s : Bits) (x y : ZMod n)
    (out : Runs C exit w (stack (Sextet.row e J (s.foldl (update y) x) y) p) t tree) :
    Runs C (f (.inl false)) w (stack (Sextet.row e J x y) p) (tape s t)
      (timed (fee K J s) tree) := by
  induction s generalizing x with
  | nil =>
    rw [show fee K J []=0+1 by simp [fee,count],timed_succ]
    exact .getB (by rw [link,instr]) out
  | cons b s ih =>
    have u := ih (update y x b) out
    cases b with
    | false =>
      rw [skip,timed_succ,timed_succ,timed_add]
      refine .getB (by rw [link,instr]) ?_
      change Runs C (f (.inl true)) w _ (false::tape s t) _
      exact .getB (by rw [link,instr]) (call link hk pos fit (some false) x y u)
    | true =>
      rw [add,timed_succ,timed_succ,timed_add,timed_add]
      refine .getB (by rw [link,instr]) ?_
      change Runs C (f (.inl true)) w _ (true::tape s t) _
      exact .getB (by rw [link,instr])
        (call link hk pos fit (some true) x y (call link hk pos fit none (x*x) y u))

def program (e : Wire K) (C : S → Cmd S) (done : S) : Place K ⊕ S → Cmd (Place K ⊕ S)
  | .inl i => instr e Sum.inl (.inr done) i
  | .inr i => embed Sum.inr (C i)

theorem outer {s : S} {a : Bits} (out : Runs C s w a t tree) :
    Runs (program e C exit) (.inr s) w a t tree := by
  induction out with
  | halt h => exact .halt (by rw [program,h];rfl)
  | read h _ ih => exact .read (by rw [program,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [program,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [program,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [program,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [program,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [program,h];rfl) ih

def lens (K : ℕ) (S : Type) : Prune.Lens (Place K ⊕ S) (Small K ⊕ S) :=
  Prune.fork (Prune.fork (Prune.identity _) (Prune.keep _ (Refit.machine K)))
    (Prune.identity _)

theorem stable (e : Wire K) (C : S → Cmd S) (done : S) (i : Place K ⊕ S)
    (v : (lens K S).ok i) :
    Prune.clean (lens K S).ok (program e C done i) := by
  rcases i with (b|⟨d,j⟩)|r
  · cases b with
    | false =>
      rw [program,instr,Prune.clean]
      intro o
      split <;> exact True.intro
    | true =>
      rw [program,instr,Prune.clean]
      intro o
      exact True.intro
  · rw [program,instr]
    refine Refit.body e d.isSome
      (ok:=(lens K S).ok) (f:=fun z => .inl (.inr (d,z)))
      (exit:=.inl (after K d)) (fun _ h => h) ?_ j v
    unfold after
    split <;> exact True.intro
  rw [program]
  cases C r <;> simp only [embed,Prune.clean] <;> intros <;> exact True.intro

def code (e : Wire K) (C : S → Cmd S) (done : S) :=
  Prune.prune (lens K S) (program e C done)

theorem power (hk : 0<K) (pos : 0<J) (fit : n<(2^K)^J) (v : ℕ) (y : ZMod n)
    (out : Runs C exit w (stack (Sextet.row e J (y^v) y) p) t tree) :
    Runs (code e C exit) (.inl (.inl false)) w
      (stack (Sextet.row e J 1 y) p) (tape v.bits.reverse t)
      (timed (fee K J v.bits.reverse) tree) := by
  have link : Linked (program e C exit) e Sum.inl (.inr exit) := fun _ => rfl
  rw [← raises y v] at out
  have h : Runs (program e C exit) (Sum.inl (Sum.inl false) : Place K ⊕ S) w
      (stack (Sextet.row e J 1 y) p) (tape v.bits.reverse t)
      (timed (fee K J v.bits.reverse) tree) :=
    drive link hk pos fit v.bits.reverse (1 : ZMod n) y (outer out)
  have ready : (lens K S).ok (Sum.inl (Sum.inl false) : Place K ⊕ S) := True.intro
  have done := Prune.simulate (lens K S) (stable e C exit) ready h
  exact done

theorem finite (K : ℕ) [Fintype S] : Nonempty (Fintype (Small K ⊕ S)) := ⟨inferInstance⟩

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.BinaryRun
