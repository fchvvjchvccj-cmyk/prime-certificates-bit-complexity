import BitRace.Replay.StretchPairedFlight

/-!
A real leading-bit gate for the marked key. Even leading zeroes must be
read. On the first true bit copy the base to the accumulator in one
sweep. All later zeroes still cause a square. Reuse the EF51 control
flow after that gate, with the EF61 ordinary product in both branches.
The EF54 mounting cost is paid unchanged from a valid ordinary frame.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Cruise

open Replay Gearbox

variable {K J n d : ℕ} {S : Type} {C : S → Cmd S} {exit : S}
  {w p t : Bits} {tree : Tree} {e : Wire K}

abbrev Place (K : ℕ) := BinaryRun.Body (Wave.Place K)
abbrev Gate (K : ℕ) := Bool ⊕ Wave.Site K Unit ⊕ Place K

def port (K : ℕ) (d : Option Bool) : Place K := .inr (d,Flight.entry K)

def after (K : ℕ) (d : Option Bool) : Place K :=
  if d=some true then port K none else .inl false

def instr (e : Wire K) (f : Place K → S) (done : S) : Place K → Cmd S
  | .inl false => .getB fun o => if o.getD false then f (.inl true) else done
  | .inl true => .getB fun o => f (port K (some (o.getD false)))
  | .inr (d,i) => Flight.code e d.isSome (fun j => f (.inr (d,j))) (f (after K d)) i

def Linked (C : S → Cmd S) (e : Wire K) (f : Place K → S) (done : S) :=
  ∀ i, C (f i)=instr e f done i

def fee (K J : ℕ) (s : Bits) := 2*s.length+1+BinaryRun.count s*Flight.cost K J

theorem skip (s : Bits) : fee K J (false::s)=Flight.cost K J+fee K J s+1+1 := by
  rw [fee,fee,BinaryRun.count,BinaryRun.count,List.length_cons,List.count_cons_of_ne (by decide : false≠true)]
  ring

theorem add (s : Bits) :
    fee K J (true::s)=Flight.cost K J+(Flight.cost K J+fee K J s)+1+1 := by
  rw [fee,fee,BinaryRun.count,BinaryRun.count,List.length_cons,List.count_cons_self]
  ring

def charge (K J : ℕ) : Bits → ℕ
  | [] => 1
  | false::s => charge K J s+1+1
  | true::s => ReadSigns.cost K J+fee K J s+1+1

theorem zeros (m : ℕ) : charge K J (List.replicate m false)=2*m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,charge,ih];omega

theorem bill (m : ℕ) (s : Bits) :
    charge K J (List.replicate m false ++ true::s) =
      2*(m+1+s.length)+1+ReadSigns.cost K J+BinaryRun.count s*Flight.cost K J := by
  induction m with
  | zero => rw [List.replicate_zero,List.nil_append,charge,fee];omega
  | succ m ih => rw [List.replicate_succ,List.cons_append,charge,ih];omega

theorem cheaper (s : Bits) : charge K J s ≤ fee K J s := by
  induction s with
  | nil => simp [charge,fee,BinaryRun.count]
  | cons b s ih =>
    cases b with
    | false => rw [charge,skip];omega
    | true =>
      have h : ReadSigns.cost K J ≤ Flight.cost K J :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos J)
      rw [charge,add]
      omega

theorem halved (s : Bits) :
    2*charge K J s ≤ BinaryRun.fee K J s+(2*s.length+1) := by
  apply (Nat.mul_le_mul_left 2 (cheaper (K:=K) (J:=J) s)).trans_eq
  rw [fee,BinaryRun.fee,Flight.half]
  ring

def mirror (e : Wire K) : Trim.Rule Unit (5*K+1) (5*K+1) := fun _ c =>
  let (_,y,z,n,t,m) := e.symm c
  ((),true,e (y,y,z,n,t,m))

theorem mirrored (e : Wire K) (J x y z n t m : ℕ) :
    (Trim.trans (mirror e) () (Gearbox.rows e J x y z n t m)).2 =
      (Gearbox.rows e J y y z n t m).map (fun c => (true,c)) := by
  induction J generalizing x y z n t m with
  | zero => rfl
  | succ J ih =>
    have h : mirror e () (e (Gearbox.col K x y z n t m)) =
        ((),true,e (Gearbox.col K y y z n t m)) := by
      simp only [mirror,Equiv.symm_apply_apply,Gearbox.col]
    rw [Gearbox.rows,Trim.trans,h,Gearbox.rows,List.map_cons]
    exact congrArg (List.cons _) (ih (x/2^K) (y/2^K) (z/2^K) (n/2^K) (t/2^K) (m/2))

def gate (e : Wire K) (f : Gate K → S) (done : S) : Gate K → Cmd S
  | .inl false => .getB fun o => if o.getD false then f (.inl true) else done
  | .inl true => .getB fun o =>
      if o.getD false then f (.inr (.inl (.entry ()))) else f (.inl false)
  | .inr (.inl r) => Trim.code (mirror e) (fun j => f (.inr (.inl j)))
      (fun _ => f (.inr (.inr (.inl false)))) r
  | .inr (.inr i) => instr e (fun j => f (.inr (.inr j))) done i

def Joined (C : S → Cmd S) (e : Wire K) (f : Gate K → S) (done : S) :=
  ∀ i, C (f i)=gate e f done i

variable [NeZero n] {f : Place K → S} {g : Gate K → S}

theorem call (link : Linked C e f exit) (hk : 0<K) (pos : 0<J)
    (fit : n<(2^K)^J) (d : Option Bool) (x y : ZMod n)
    (out : Runs C (f (after K d)) w
      (stack (Sextet.row e J (if d.isSome then x*x else x*y) y) p) t tree) :
    Runs C (f (port K d)) w (stack (Sextet.row e J x y) p) t
      (timed (Flight.cost K J) tree) := by
  have linked : Flight.Linked C e d.isSome (fun i => f (.inr (d,i))) (f (after K d)) :=
    fun i => link (.inr (d,i))
  apply Flight.run linked hk pos (ZMod.val_lt x) (ZMod.val_lt y) fit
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
    (out : Runs C exit w (stack (Sextet.row e J (s.foldl (BinaryRun.update y) x) y) p) t tree) :
    Runs C (f (.inl false)) w (stack (Sextet.row e J x y) p) (BinaryRun.tape s t)
      (timed (fee K J s) tree) := by
  induction s generalizing x with
  | nil =>
    rw [show fee K J []=0+1 by simp [fee,BinaryRun.count],timed_succ]
    exact .getB (by rw [link,instr]) out
  | cons b s ih =>
    have u := ih (BinaryRun.update y x b) out
    cases b with
    | false =>
      rw [skip,timed_succ,timed_succ,timed_add]
      refine .getB (by rw [link,instr]) ?_
      change Runs C (f (.inl true)) w _ (false::BinaryRun.tape s t) _
      exact .getB (by rw [link,instr]) (call link hk pos fit (some false) x y u)
    | true =>
      rw [add,timed_succ,timed_succ,timed_add,timed_add]
      refine .getB (by rw [link,instr]) ?_
      change Runs C (f (.inl true)) w _ (true::BinaryRun.tape s t) _
      exact .getB (by rw [link,instr])
        (call link hk pos fit (some true) x y (call link hk pos fit none (x*x) y u))

theorem wake (h : Joined C e g exit) (hk : 0<K) (pos : 0<J)
    (fit : n<(2^K)^J) (s : Bits) (y : ZMod n)
    (out : Runs C exit w
      (stack (Sextet.row e J (s.foldl (BinaryRun.update y) 1) y) p) t tree) :
    Runs C (g (.inl false)) w (stack (Sextet.row e J 1 y) p) (BinaryRun.tape s t)
      (timed (charge K J s) tree) := by
  induction s with
  | nil =>
    rw [show charge K J []=0+1 from rfl,timed_succ]
    exact .getB (by rw [h,gate]) out
  | cons b s ih =>
    cases b with
    | false =>
      have skipOne : BinaryRun.update y 1 false=1 := by simp [BinaryRun.update]
      rw [List.foldl_cons,skipOne] at out
      rw [charge,timed_succ,timed_succ]
      refine .getB (by rw [h,gate]) ?_
      change Runs C (g (.inl true)) w _ (false::BinaryRun.tape s t) _
      exact .getB (by rw [h,gate]) (ih out)
    | true =>
      have useOne : BinaryRun.update y 1 true=y := by simp [BinaryRun.update]
      rw [List.foldl_cons,useOne] at out
      have link : Linked C e (fun i => g (.inr (.inr i))) exit :=
        fun i => h (.inr (.inr i))
      have ready := drive link hk pos fit s y y out
      have pre : Trim.Linked C (mirror e) (fun j => g (.inr (.inl j)))
          (fun _ => g (.inr (.inr (.inl false)))) := fun j => h (.inr (.inl j))
      have copied := Gearbox.pass pre () pos
        (Gearbox.count e J (1 : ZMod n).val y.val 1 n 0 1)
        (Gearbox.count e J y.val y.val 1 n 0 1)
        (mirrored e J (1 : ZMod n).val y.val 1 n 0 1) ready
      rw [charge,timed_succ,timed_succ,timed_add]
      refine .getB (by rw [h,gate]) ?_
      change Runs C (g (.inl true)) w _ (true::BinaryRun.tape s t) _
      exact .getB (by rw [h,gate]) copied

abbrev Station (K : ℕ) (S : Type) := Spout.Site K ⊕ Gate K ⊕ S

def code (e : Wire K) (d : ℕ) (C : S → Cmd S) (exit : S) : Station K S → Cmd (Station K S)
  | .inl i => Spout.instr e d Sum.inl (.inr (.inl (.inl false))) i
  | .inr (.inl i) => gate e (fun j => .inr (.inl j)) (.inr (.inr exit)) i
  | .inr (.inr i) => embed (fun j => .inr (.inr j)) (C i)

def total (K J n d : ℕ) := Mount.charge K J J d+1+charge K J (Mount.keys K J n d)

theorem power (hk : 0<K) (ok : d≤K) (pos : 0<J) (fit : n<(2^K)^J) (y : ZMod n)
    (out : Runs C exit w (stack (Sextet.row e J (y^(n/2^d)) y) p) t tree) :
    Runs (code e d C exit) (.inl (.inl ())) w (stack (Sextet.row e J 1 y) p) t
      (timed (total K J n d) tree) := by
  have pre : Spout.Linked (code e d C exit) e d Sum.inl (.inr (.inl (.inl false))) :=
    fun _ => rfl
  have post : Joined (code e d C exit) e (fun i => .inr (.inl i)) (.inr (.inr exit)) :=
    fun _ => rfl
  have incl : ∀ i, code e d C exit (.inr (.inr i))=embed (fun j => .inr (.inr j)) (C i) :=
    fun _ => rfl
  rw [← Mount.result ok pos fit y] at out
  have ready := wake post hk pos fit (Mount.keys K J n d) y
    (Mount.inheritRun (D:=code e d C exit)
      (g:=fun i : S => (Sum.inr (Sum.inr i) : Station K S)) incl out)
  rw [total,timed_add]
  exact Mount.load pre ok pos (1 : ZMod n).val y.val 1 n 0 ready

theorem finite (K : ℕ) [Fintype S] : Nonempty (Fintype (Station K S)) := by
  obtain ⟨h⟩ := Spout.finite K
  exact ⟨inferInstance⟩

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Cruise
