import BitRace.Replay.StretchPairedGearbox

/-!
A fixed finite controller for the unscaled modular product (or square).
All register-file passes are charged. Rewind the marker and restore z=1
after each invocation. This is a service on well-formed private frames,
not a decoder of untrusted arbitrary strings.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Lathe

open Gearbox Horner Replay

variable {K J i j x y u z n t m : ℕ}

def source (sq : Bool) (x y : ℕ) := if sq then x else y

abbrev Ready (K : ℕ) := Block K × Bool
abbrev Prep (K : ℕ) := Trim.PC (Ready K) (5*K+1) (5*K+1)

def form (e : Wire K) (sq start : Bool) :
    Trim.Rule (Ready K) (5*K+1) (5*K+1) :=
  fun q c =>
    let (x,y,_,n,t,_) := e.symm c
    let d := if sq then x else y
    ((d,false),true,e (if start then x else t,y,
      if start then d else low K q.2.toNat,n,low K 0,q.2))

def after (e : Wire K) (sq start flag : Bool) (J x y n t : ℕ) :=
  rows e J (if start then x else t) y
    (if start then source sq x y else flag.toNat) n 0 flag.toNat

theorem initialRow (e : Wire K) (sq start : Bool) (q : Ready K)
    (x y z n t m : ℕ) (J : ℕ) (hk : 0<K) :
    let r := Trim.trans (form e sq start) q (rows e J x y z n t m)
    r.2=(after e sq start q.2 J x y n t).map (fun c => (true,c)) ∧
      (0<J → r.1.1=top K J (source sq x y)) := by
  induction J generalizing q x y z n t m with
  | zero => exact ⟨rfl,by omega⟩
  | succ J ih =>
    let d := low K (source sq x y)
    have pair : (if sq then low K x else low K y)=d := by cases sq <;> rfl
    have bit : mark q.2.toNat=q.2 := by cases q.2 <;> rfl
    have low2 : q.2.toNat/2=0 := Nat.div_eq_of_lt (Bool.toNat_lt _)
    have pow : q.2.toNat/2^K=0 := Nat.div_eq_of_lt
      ((Bool.toNat_lt _).trans_le (Nat.one_lt_two_pow hk.ne'))
    obtain ⟨shape,tail⟩ := ih (d,false) (x/2^K) (y/2^K) (z/2^K) (n/2^K) (t/2^K) (m/2)
    have ht : form e sq start q (e (col K x y z n t m)) =
        ((d,false),true,e (if start then low K x else low K t,low K y,
          if start then d else low K q.2.toNat,low K n,low K 0,q.2)) := by
      simp only [form,Equiv.symm_apply_apply,col,pair]
    dsimp only
    rw [rows,Trim.trans,ht]
    dsimp only
    constructor
    · rw [shape]
      cases start <;> cases sq <;>
        simp only [after,rows,col,source,d,bit,pow,low2,Bool.toNat_false,Nat.zero_div,
          Bool.false_eq_true,ite_false,ite_true,List.map_cons]
    intro _
    cases J with
    | zero =>
      change d=low K (source sq x y/(2^K)^0)
      rw [pow_zero,Nat.div_one]
    | succ J =>
      have endp := tail (Nat.succ_pos _)
      have seq : source sq (x/2^K) (y/2^K)=source sq x y/2^K := by cases sq <;> rfl
      rw [seq,top,Nat.add_sub_cancel,Nat.div_div_eq_div_mul,← pow_succ'] at endp
      exact endp

def slice (K J i u x n : ℕ) := (u/(2^K)^(J-i)*x)%n

theorem move (live : i<J) (K u x n : ℕ) :
    amount (top K J ((2^K)^i*u)) x (slice K J i u x n)%n =
      slice K J (i+1) u x n := by
  let b := 2^K
  let j := J-(i+1)
  let v := u/b^j
  have pos : 0<b := Nat.two_pow_pos _
  have digit : top K J (b^i*u) = low K v := by
    change low K (b^i*u/b^(J-1))=low K (u/b^j)
    rw [show J-1=i+j by unfold j;omega,pow_add,Nat.mul_div_mul_left _ _ (pow_pos pos i)]
  have h : slice K J i u x n=(v/b*x)%n := by
    change (u/b^(J-i)*x)%n=(u/b^j/b*x)%n
    rw [show J-i=j+1 by unfold j;omega,pow_succ,← Nat.div_div_eq_div_mul]
  change amount (top K J (b^i*u)) x (slice K J i u x n)%n=(v*x)%n
  rw [digit,h,amount]
  change (b*((v/b*x)%n)+(v%b)*x)%n=(v*x)%n
  rw [← Nat.mod_add_mod (b*((v/b*x)%n)),Nat.mul_mod_mod,Nat.mod_add_mod,
    ← Nat.mul_assoc,← Nat.add_mul,Nat.add_comm _ (v%b),Nat.mod_add_div]

theorem stop (live : i<J) : last J (2^i)=true ↔ i+1=J := by
  rw [last,mark,decide_eq_true_eq]
  rcases (Nat.succ_le_of_lt live).eq_or_lt with done|more
  · rw [show J=i+1 by omega,Nat.add_sub_cancel,Nat.div_self (by positivity)]
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  have d : 2^i<2^(J-1) := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Nat.div_eq_of_lt d]
  omega

abbrev Place (K : ℕ) :=
  (Bool × Prep K) ⊕ (Block K × Option (Guess K) × Gearbox.PC K)

def port (K : ℕ) (mode : Bool) : Place K := .inl (mode,.entry (0,true))

def beginAt (a : Block K) : Place K := .inr (a,none,.entry (Gearbox.blank K))

variable {S : Type} {C : S → Cmd S} {w p b : Bits} {tree : Tree}
  {e : Wire K} {sq : Bool} {f : Place K → S} {exit : S}

def turn (f : Place K → S) (last : Bool) (a : Block K) :=
  if last then f (port K false) else f (beginAt a)

def finish (f : Place K → S) (exit : S) (mode : Bool) (v : Ready K) :=
  if mode then f (beginAt v.1) else exit

def code (e : Wire K) (sq : Bool) (f : Place K → S) (exit : S) : Place K → Cmd S
  | .inl (mode,pc) => Trim.code (form e sq mode) (fun t => f (.inl (mode,t)))
      (finish f exit mode) pc
  | .inr (a,none,pc) => Trim.code (rule e a none) (fun t => f (.inr (a,none,t)))
      (Gearbox.choose (fun r t => f (.inr (a,some r,t)))) pc
  | .inr (a,some r,pc) => Trim.code (rule e a (some r)) (fun t => f (.inr (a,some r,t)))
      (Gearbox.resume (turn f)) pc

def Linked (C : S → Cmd S) (e : Wire K) (sq : Bool) (f : Place K → S) (exit : S) :=
  ∀ i, C (f i) = code e sq f exit i

def frame (e : Wire K) (J x y u n i : ℕ) :=
  rows e J x y ((2^K)^i*u) n (slice K J i u x n) (2^i)

theorem loop (h : Linked C e sq f exit) (live : 0<j) (time : i+j=J)
    (small : x<n) (fit : n<(2^K)^J) (y u : ℕ)
    (out : Runs C (f (port K false)) w (stack (frame e J x y u n J) p) b tree) :
    Runs C (f (beginAt (top K J ((2^K)^i*u)))) w (stack (frame e J x y u n i) p) b
      (timed (j*(2*ReadSigns.cost K J)) tree) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    have active : i<J := by omega
    have valid : slice K J i u x n<n := Nat.mod_lt _ (by omega)
    let a := top K J ((2^K)^i*u)
    let left := fun t => f (.inr (a,none,t))
    let right := fun r t => f (.inr (a,some r,t))
    have first : Trim.Linked C (rule e a none) left (Gearbox.choose right) :=
      fun pc => h (.inr (a,none,pc))
    have second : ∀ r, Trim.Linked C (rule e a (some r)) (right r) (Gearbox.resume (turn f)) :=
      fun r pc => h (.inr (a,some r,pc))
    rw [Nat.succ_mul j (2*ReadSigns.cost K J),Nat.add_comm (j*(2*ReadSigns.cost K J)),timed_add]
    apply twice a first second (by omega) small valid fit y ((2^K)^i*u) (2^i)
    unfold a
    rw [move active,← Nat.mul_assoc,← pow_succ' (2^K),
      ← pow_succ' 2,turn]
    by_cases final : j=0
    · rw [ite_eq_left ((stop active).mpr (by omega)),final,Nat.zero_mul,
        show i+1=J by omega]
      exact out
    rw [ite_eq_right (mt (stop active).mp (by omega))]
    exact ih (by omega) (by omega)

def cost (K J : ℕ) := (2*J+2)*ReadSigns.cost K J

theorem run (h : Linked C e sq f exit) (hk : 0<K) (pos : 0<J)
    (small : x<n) (other : y<n) (fit : n<(2^K)^J)
    (out : Runs C exit w (stack (rows e J (x*source sq x y%n) y 1 n 0 1) p) b tree) :
    Runs C (f (port K true)) w (stack (rows e J x y 1 n 0 1) p) b
      (timed (cost K J) tree) := by
  let u := source sq x y
  have su : u<(2^K)^J := by
    have : u<n := by unfold u source;split <;> assumption
    exact this.trans fit
  let q : Ready K := (0,true)
  have trim (mode : Bool) : Trim.Linked C (form e sq mode) (fun t => f (.inl (mode,t)))
      (finish f exit mode) := fun pc => h (.inl (mode,pc))
  have closing : Runs C (f (port K false)) w (stack (frame e J x y u n J) p) b
      (timed (ReadSigns.cost K J) tree) := by
    have eq : slice K J J u x n=x*u%n := by
      rw [slice,Nat.sub_self,pow_zero,Nat.div_one,Nat.mul_comm u]
    have shape := initialRow e sq false q x y ((2^K)^J*u) n (slice K J J u x n) (2^J) J hk
    have exactly : after e sq false q.2 J x y n (slice K J J u x n) =
        rows e J (x*u%n) y 1 n 0 1 := by rw [eq];rfl
    have proof := shape.1.trans (congrArg (List.map (fun c => (true,c))) exactly)
    exact Gearbox.pass (trim false) q pos (count e _ _ _ _ _ _ _) (count e _ _ _ _ _ _ _)
      proof out
  have inner := loop (i:=0) h pos (Nat.zero_add _) small fit y u closing
  have begin : slice K J 0 u x n=0 := by
    rw [slice,Nat.sub_zero,Nat.div_eq_of_lt su,Nat.zero_mul,Nat.zero_mod]
  rw [frame,pow_zero,pow_zero,Nat.one_mul,begin] at inner
  have shape := initialRow e sq true q x y 1 n 0 1 J hk
  have bill : cost K J=ReadSigns.cost K J +
      (J*(2*ReadSigns.cost K J)+ReadSigns.cost K J) := by
    rw [cost,Nat.add_mul,Nat.mul_left_comm J 2]
    rw [Nat.mul_assoc]
    omega
  rw [bill,timed_add,timed_add]
  refine Gearbox.pass (trim true) q pos (count e J x y 1 n 0 1) (count e J x y u n 0 1)
    shape.1 ?_
  rw [finish,ite_eq_left (show true=true from rfl),shape.2 pos]
  exact inner

theorem finite (K : ℕ) : Nonempty (Fintype (Place K)) := ⟨inferInstance⟩

def program (e : Wire K) (sq : Bool) (exit : S) (C : S → Cmd S) :
    Place K ⊕ S → Cmd (Place K ⊕ S)
  | .inl r => code e sq Sum.inl (.inr exit) r
  | .inr s => embed Sum.inr (C s)

theorem lift {s : S} {a : Bits} (r : Runs C s w a b tree) :
    Runs (program e sq exit C) (.inr s) w a b tree := by
  induction r with
  | halt h => exact .halt (by rw [program,h];rfl)
  | read h _ ih => exact .read (by rw [program,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [program,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [program,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [program,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [program,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [program,h];rfl) ih

theorem standalone (e : Wire K) (sq : Bool) (hk : 0<K) (pos : 0<J)
    (small : x<n) (other : y<n) (fit : n<(2^K)^J)
    (out : Runs C exit w (stack (rows e J (x*source sq x y%n) y 1 n 0 1) p) b tree) :
    Runs (program e sq exit C) (.inl (port K true)) w (stack (rows e J x y 1 n 0 1) p) b
      (timed (cost K J) tree) := by
  have linked : Linked (program e sq exit C) e sq Sum.inl (.inr exit) := fun _ => rfl
  apply run linked hk pos small other fit
  exact lift out

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Lathe
