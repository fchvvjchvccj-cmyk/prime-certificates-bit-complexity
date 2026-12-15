import BitRace.Replay.StretchPairedWave
import BitRace.Replay.StretchPairedMount

/-!
Retimed product, arbitrary ordinary residues. Exactly one physical
opening sweep simultaneously installs all work lanes and selects the
first quotient. The following J sweeps each write one digit. If another
digit is needed, its value is already present in the previous latch and
its new quotient is selected during this write. The final write includes
the reset. No continuation reads a future digit from the input tape.
Both stack tails, the input, and the other operand are preserved.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Flight

open Replay Gearbox Horner

variable {K J i j x y n u : ℕ} {S : Type} {C : S → Cmd S} {exit : S}
  {w p b : Bits} {tree : Tree} {e : Wire K} {sq : Bool} {f : Wave.Place K → S}

def idle (K : ℕ) : Lathe.Ready K := (0,true)

def entry (K : ℕ) : Wave.Place K :=
  .inl (.entry (idle K,fun _ => Gearbox.blank K))

def mid (a : Block K) (r : Guess K) (z : Block K) : Wave.Place K :=
  .inr (a,r,.inl (z,.entry (Gearbox.blank K,fun _ => Gearbox.blank K)))

def endAt (a : Block K) (r : Guess K) : Wave.Place K :=
  .inr (a,r,.inr (.entry (Gearbox.blank K,idle K)))

def hub (a : Block K) (v : Latch K) : Wave.Place K :=
  if v.flag then endAt a (Wave.digit v) else mid a (Wave.digit v) v.feed

def firstPC (f : Wave.Place K → S) (v : Wave.Open K) :=
  f (hub v.1.1 (v.2 v.1.1))

def nextPC (f : Wave.Place K → S) (z : Block K) (v : Wave.Move K) :=
  f (hub z (v.2 ()))

def code (e : Wire K) (sq : Bool) (f : Wave.Place K → S) (exit : S) :
    Wave.Place K → Cmd S
  | .inl pc =>
    Trim.code (Wave.eye e (Lathe.form e sq true) id)
      (fun t => f (.inl t)) (firstPC f) pc
  | .inr (a,r,.inl (z,pc)) =>
    Trim.code (Wave.eye e (Gearbox.rule e a (some r)) (fun _ : Unit => z))
      (fun t => f (.inr (a,r,.inl (z,t)))) (nextPC f z) pc
  | .inr (a,r,.inr pc) =>
    Trim.code (Wave.both (Gearbox.rule e a (some r)) (Lathe.form e sq false))
      (fun t => f (.inr (a,r,.inr t))) (fun _ => exit) pc

def Linked (C : S → Cmd S) (e : Wire K) (sq : Bool) (f : Wave.Place K → S) (exit : S) :=
  ∀ i, C (f i)=code e sq f exit i

abbrev Sheet (K : ℕ) := List (Column (5*K+1))

def live (A : Trim.Rule S (5*K+1) (5*K+1)) (q : S) (cs ds : Sheet K) :=
  (Trim.trans A q cs).2=ds.map (fun c => (true,c))

variable {cs ds es : Sheet K}

theorem start (h : Linked C e sq f exit) (pos : 0<J)
    (left : cs.length=J) (right : ds.length=J)
    (shape : live (Lathe.form e sq true) (idle K) cs ds) (a : Block K)
    (tap : (Trim.trans (Lathe.form e sq true) (idle K) cs).1.1=a)
    (out : Runs C (f (hub a (Wave.look e a ds))) w (stack ds p) b tree) :
    Runs C (f (entry K)) w (stack cs p) b (timed (ReadSigns.cost K J) tree) := by
  have link : Trim.Linked C (Wave.eye e (Lathe.form e sq true) id)
      (fun t => f (.inl t)) (firstPC f) := fun pc => h (.inl pc)
  have done := Wave.sweep e (Lathe.form e sq true) id (idle K) (cs:=cs) (ds:=ds) shape
  refine Gearbox.pass link (idle K,fun _ => Gearbox.blank K) pos left right
    (congrArg Prod.snd done) ?_
  rw [done,firstPC]
  dsimp only [id]
  rw [tap]
  exact out

theorem advance (h : Linked C e sq f exit) (pos : 0<J)
    (left : cs.length=J) (right : ds.length=J) (a : Block K) (r : Guess K) (z : Block K)
    (shape : live (Gearbox.rule e a (some r)) (Gearbox.blank K) cs ds)
    (out : Runs C (f (hub z (Wave.look e z ds))) w (stack ds p) b tree) :
    Runs C (f (mid a r z)) w (stack cs p) b (timed (ReadSigns.cost K J) tree) := by
  have link : Trim.Linked C (Wave.eye e (Gearbox.rule e a (some r)) (fun _ : Unit => z))
      (fun t => f (.inr (a,r,.inl (z,t)))) (nextPC f z) :=
    fun pc => h (.inr (a,r,.inl (z,pc)))
  have done := Wave.sweep e (Gearbox.rule e a (some r)) (fun _ : Unit => z)
    (Gearbox.blank K) (cs:=cs) (ds:=ds) shape
  refine Gearbox.pass link (Gearbox.blank K,fun _ => Gearbox.blank K) pos left right
    (congrArg Prod.snd done) ?_
  rw [done]
  exact out

theorem reset (h : Linked C e sq f exit) (pos : 0<J)
    (left : cs.length=J) (right : es.length=J) (a : Block K) (r : Guess K)
    (shape : live (Gearbox.rule e a (some r)) (Gearbox.blank K) cs ds)
    (back : live (Lathe.form e sq false) (idle K) ds es)
    (out : Runs C exit w (stack es p) b tree) :
    Runs C (f (endAt a r)) w (stack cs p) b (timed (ReadSigns.cost K J) tree) := by
  have link : Trim.Linked C (Wave.both (Gearbox.rule e a (some r)) (Lathe.form e sq false))
      (fun t => f (.inr (a,r,.inr t))) (fun _ => exit) := fun pc => h (.inr (a,r,.inr pc))
  have done := Wave.closing (Gearbox.rule e a (some r)) (Lathe.form e sq false)
    (Gearbox.blank K) (idle K) (cs:=cs) (ds:=ds) (es:=es) shape back
  exact Gearbox.pass link (Gearbox.blank K,idle K) pos left right done out

def headAt (K J i u : ℕ) := Gearbox.top K J ((2^K)^i*u)

def tapAt (e : Wire K) (J x y u n i : ℕ) :=
  Wave.look e (headAt K J i u) (Lathe.frame e J x y u n i)

theorem stage (e : Wire K) (active : i<J) (small : x<n) (fit : n<(2^K)^J) (y u : ℕ) :
    let v := tapAt e J x y u n i
    v.flag=Gearbox.last J (2^i) ∧ v.feed=headAt K J (i+1) u ∧
    live (Gearbox.rule e (headAt K J i u) (some (Wave.digit v))) (Gearbox.blank K)
      (Lathe.frame e J x y u n i) (Lathe.frame e J x y u n (i+1)) := by
  have st : Lathe.slice K J i u x n<n := Nat.mod_lt _ (by omega)
  have now := Wave.now e (headAt K J i u) y ((2^K)^i*u) (2^i) (by omega) small st fit
  refine ⟨now.1,?_,?_⟩
  · rw [headAt,pow_succ' (2^K),Nat.mul_assoc]
    exact now.2.1
  have step := Wave.writeBack e (headAt K J i u) (Wave.digit (tapAt e J x y u n i))
    y ((2^K)^i*u) (2^i) small st fit now.2.2
  rw [show Horner.amount (headAt K J i u) x (Lathe.slice K J i u x n)%n =
      Lathe.slice K J (i+1) u x n from Lathe.move active K u x n,
    ← Nat.mul_assoc,← pow_succ' (2^K),← pow_succ' 2 i] at step
  exact step

theorem loop (h : Linked C e sq f exit) (hk : 0<K) (alive : 0<j) (phase : i+j=J)
    (small : x<n) (fit : n<(2^K)^J) (y u : ℕ)
    (out : Runs C exit w (stack (Gearbox.rows e J (x*u%n) y 1 n 0 1) p) b tree) :
    Runs C (f (hub (headAt K J i u) (tapAt e J x y u n i))) w
      (stack (Lathe.frame e J x y u n i) p) b (timed (j*ReadSigns.cost K J) tree) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    have active : i<J := by omega
    have pos : 0<J := by omega
    obtain ⟨flag,feed,written⟩ := stage e active small fit y u
    rw [hub,flag,Nat.succ_mul j (ReadSigns.cost K J),Nat.add_comm (j*ReadSigns.cost K J),timed_add]
    by_cases last : j=0
    · rw [ite_eq_left ((Lathe.stop active).mpr (by omega)),last,Nat.zero_mul]
      rw [show i+1=J by omega] at written
      have eq : Lathe.slice K J J u x n=x*u%n := by
        rw [Lathe.slice,Nat.sub_self,pow_zero,Nat.div_one,Nat.mul_comm u]
      have form := Lathe.initialRow e sq false (idle K) x y ((2^K)^J*u) n
        (Lathe.slice K J J u x n) (2^J) J hk
      have back : live (Lathe.form e sq false) (idle K) (Lathe.frame e J x y u n J)
          (Gearbox.rows e J (x*u%n) y 1 n 0 1) := by
        apply form.1.trans
        rw [eq]
        rfl
      exact reset (cs:=Lathe.frame e J x y u n i) (ds:=Lathe.frame e J x y u n J) h pos (Gearbox.count e _ _ _ _ _ _ _) (Gearbox.count e _ _ _ _ _ _ _)
        _ _ written back out
    rw [ite_eq_right (mt (Lathe.stop active).mp (by omega)),feed]
    exact advance (cs:=Lathe.frame e J x y u n i) (ds:=Lathe.frame e J x y u n (i+1)) h pos (Gearbox.count e _ _ _ _ _ _ _) (Gearbox.count e _ _ _ _ _ _ _) _ _ _
      written (ih (i:=i+1) (by omega) (by omega))

def cost (K J : ℕ) := (J+1)*ReadSigns.cost K J

theorem run (h : Linked C e sq f exit) (hk : 0<K) (pos : 0<J)
    (small : x<n) (other : y<n) (fit : n<(2^K)^J)
    (out : Runs C exit w (stack (Gearbox.rows e J (x*Lathe.source sq x y%n) y 1 n 0 1) p) b tree) :
    Runs C (f (entry K)) w (stack (Gearbox.rows e J x y 1 n 0 1) p) b
      (timed (cost K J) tree) := by
  let v := Lathe.source sq x y
  have sv : v<(2^K)^J := by
    have : v<n := by unfold v Lathe.source;split <;> assumption
    exact this.trans fit
  have inner := loop (i:=0) h hk pos (Nat.zero_add _) small fit y v out
  have zero : Lathe.slice K J 0 v x n=0 := by
    rw [Lathe.slice,Nat.sub_zero,Nat.div_eq_of_lt sv,Nat.zero_mul,Nat.zero_mod]
  have shape : Lathe.frame e J x y v n 0 = Gearbox.rows e J x y v n 0 1 := by
    rw [Lathe.frame,pow_zero,pow_zero,Nat.one_mul,zero]
  rw [tapAt,shape,headAt,pow_zero,Nat.one_mul] at inner
  have setup := Lathe.initialRow e sq true (idle K) x y 1 n 0 1 J hk
  rw [cost,Nat.succ_mul J (ReadSigns.cost K J),Nat.add_comm (J*ReadSigns.cost K J),timed_add]
  exact start (ds:=Gearbox.rows e J x y v n 0 1) h pos (Gearbox.count e _ _ _ _ _ _ _) (Gearbox.count e _ _ _ _ _ _ _)
    setup.1 (Gearbox.top K J v) (setup.2 pos) inner

theorem half (K J : ℕ) : Lathe.cost K J=2*cost K J := by
  rw [Lathe.cost,cost]
  ring

def program (e : Wire K) (sq : Bool) (C : S → Cmd S) (done : S) :
    Wave.Place K ⊕ S → Cmd (Wave.Place K ⊕ S)
  | .inl i => code e sq Sum.inl (.inr done) i
  | .inr i => embed Sum.inr (C i)

theorem standalone (hk : 0<K) (pos : 0<J)
    (small : x<n) (other : y<n) (fit : n<(2^K)^J)
    (out : Runs C exit w (stack (Gearbox.rows e J (x*Lathe.source sq x y%n) y 1 n 0 1) p) b tree) :
    Runs (program e sq C exit) (.inl (entry K)) w (stack (Gearbox.rows e J x y 1 n 0 1) p) b
      (timed (cost K J) tree) := by
  have linked : Linked (program e sq C exit) e sq Sum.inl (.inr exit) := fun _ => rfl
  have incl : ∀ i, program e sq C exit (.inr i)=embed Sum.inr (C i) := fun _ => rfl
  exact run linked hk pos small other fit (Mount.inheritRun incl out)

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Flight
