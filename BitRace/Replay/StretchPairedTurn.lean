import BitRace.Replay.StretchPairedIntake

/-!
The post-coin turn is a literal stack pass. Reading the three tracks in
reverse order makes the input a most-significant-bit-first Horner stream.
The finite register is either the entire integer below 1296 or its residue
modulo 210 with an overflow tag that never disappears. Empty A dispatches
without looking at any unbounded quantity. Small inputs and large multiples
of 2,3,5,7 need no arithmetic service. The other case is an explicit port,
not an instruction providing arithmetic for free.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Turn

open Replay Intake

variable {Q : Type} {n : ℕ}

abbrev Reg := Fin 1296 ⊕ ZMod 210
abbrev Phase := Option Bool ⊕ Option Bool ⊕ Option Bool
abbrev Next (Q : Type) := (Reg × Phase) ⊕ Bool ⊕ Q
abbrev Backend (Q : Type) := Q → Cmd (Desk (Next Q))

def mark (n : ℕ) : Reg :=
  if h : n < 1296 then .inl ⟨n,h⟩ else .inr (n : ZMod 210)

def advance (x : Bool) : Reg → Reg
  | .inl t => mark (Nat.bit x t.val)
  | .inr r => .inr (2*r + (x.toNat : ZMod 210))

theorem foldBit (x : Bool) (n : ℕ) :
    advance x (mark n) = mark (Nat.bit x n) := by
  by_cases h : n < 1296
  · exact (congrArg (advance x) (show mark n = .inl ⟨n,h⟩ from dite_eq_left h))
  have more : ¬ Nat.bit x n < 1296 := by rw [Nat.bit_val]; omega
  rw [mark,dite_eq_right h,advance,mark,dite_eq_right more,Nat.bit_val,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

def dseek (m : Reg) (d : Option Bool) : Next Q := .inl (m,.inl d)
def cseek (m : Reg) (c : Option Bool) : Next Q := .inl (m,.inr (.inl c))
def xseek (m : Reg) (x : Option Bool) : Next Q := .inl (m,.inr (.inr x))
def stop (y : Bool) : Next Q := .inr (.inl y)
def back (q : Q) : Next Q := .inr (.inr q)

def endpoint (q : Q) : Reg → Next Q
  | .inl t => stop (decide t.val.Prime)
  | .inr r => if r.val.Coprime 210 then back q else stop false

def Eligible (n : ℕ) : Prop := 1296 ≤ n ∧ n.Coprime 210

theorem wheel (n : ℕ) :
    (n : ZMod 210).val.Coprime 210 ↔ n.Coprime 210 := by
  rw [ZMod.val_natCast,Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,
    ← Nat.gcd_rec 210 n,Nat.gcd_comm 210 n]

theorem primePass (hp : n.Prime) (h : 1296 ≤ n) : Eligible n := by
  refine ⟨h,hp.coprime_iff_not_dvd.mpr ?_⟩
  intro dvd
  have := Nat.le_of_dvd (by decide : 0 < 210) dvd
  omega

theorem blocked (q : Q) (z : Bits) (no : ¬ Eligible n) :
    endpoint q (mark n) = stop (test n z) := by
  by_cases h : n < 1296
  · rw [test,ite_eq_left h]
    exact congrArg (endpoint q) (show mark n = .inl ⟨n,h⟩ from dite_eq_left h)
  have bad : ¬ (n : ZMod 210).val.Coprime 210 :=
    fun c => no ⟨by omega,(wheel n).mp c⟩
  have reject : test n z = false := by
    rw [test,ite_eq_right h,Bool.eq_false_iff]
    exact fun ok => no (primePass (Coupled.secure ok) (by omega))
  rw [mark,dite_eq_right h,endpoint,ite_eq_right bad,reject]

theorem routed (q : Q) (ok : Eligible n) : endpoint q (mark n) = back q := by
  rw [mark,dite_eq_right (not_lt.mpr ok.1),endpoint,ite_eq_left ((wheel n).mpr ok.2)]

def onD (q : Q) (m : Reg) : Option Bool → Desk (Next Q)
  | none => enter (endpoint q m)
  | some d => enter (dseek m (some d))

def onC (m : Reg) : Option Bool → Desk (Next Q)
  | none => enter (stop false)
  | some c => enter (cseek m (some c))

def onX (m : Reg) : Option Bool → Desk (Next Q)
  | none => enter (stop false)
  | some x => enter (xseek m (some x))

def table (q : Q) (K : Backend Q) : Next Q → Cmd (Desk (Next Q))
  | .inl (m,.inl none) => .getA (onD q m)
  | .inl (m,.inl (some d)) => .putB d (enter (cseek m none))
  | .inl (m,.inr (.inl none)) => .getA (onC m)
  | .inl (m,.inr (.inl (some c))) => .putB c (enter (xseek m none))
  | .inl (m,.inr (.inr none)) => .getA (onX m)
  | .inl (m,.inr (.inr (some x))) => .putB x (enter (dseek (advance x m) none))
  | .inr (.inl y) => .halt y
  | .inr (.inr s) => K s

def full (q : Q) (K : Backend Q) := code (dseek (mark 0) none) (table q K)

theorem addresses [Fintype Q] :
    ∃ k : ℕ, ∃ e : Addr (Desk (Next Q)) ≃ Fin (k+1), e (active (rd none)) = 0 :=
  Intake.addresses

def woven : Bits → Bits → Bits
  | t::x,c::d::z => t::c::d::woven x z
  | _,_ => []

def splitRows : Bits → Bits × Bits
  | t::c::d::b =>
    let r := splitRows b
    (t::r.1,c::d::r.2)
  | _ => ([],[])

theorem unweave (x z : Bits) (h : z.length=2*x.length) :
    splitRows (woven x z) = (x,z) ∧ (woven x z).length = 3*x.length := by
  induction x generalizing z with
  | nil =>
    have e : z=[] := List.length_eq_zero_iff.mp (by simpa using h)
    subst z
    exact ⟨rfl,rfl⟩
  | cons t x ih =>
    rcases z with _|⟨c,_|⟨d,z⟩⟩
    · simp only [List.length_nil,List.length_cons] at h
      omega
    · simp only [List.length_cons,List.length_nil] at h
      omega
    simp only [List.length_cons] at h
    obtain ⟨r,l⟩ := ih z (by omega)
    rw [woven,splitRows,r]
    refine ⟨rfl,?_⟩
    simp only [List.length_cons]
    omega

def readNum : Bits → ℕ
  | [] => 0
  | x::xs => Nat.bit x (readNum xs)

theorem restore (n : ℕ) : readNum n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h,readNum,ih]

theorem oneRow (q : Q) (K : Backend Q) (m : Reg) (t c d : Bool) (a b : Bits)
    (w : ℕ) (y : Bool)
    (cont : Runs (full q K) (enter (dseek (advance t m) none))
      [] a (t::c::d::b) (wait w y)) :
    Runs (full q K) (enter (dseek m none)) [] (d::c::t::a) b (wait (w+6) y) := by
  refine Runs.getA (j := onD q m) rfl ?_
  refine Runs.putB (bit := d) (q := enter (cseek m none)) rfl ?_
  refine Runs.getA (j := onC m) rfl ?_
  refine Runs.putB (bit := c) (q := enter (xseek m none)) rfl ?_
  refine Runs.getA (j := onX m) rfl ?_
  exact Runs.putB (bit := t) (q := enter (dseek (advance t m) none)) rfl cont

theorem rows (q : Q) (K : Backend Q) (x z a b : Bits) (w : ℕ) (y : Bool)
    (h : z.length=2*x.length)
    (cont : Runs (full q K) (enter (dseek (mark (readNum x)) none))
      [] a (woven x z ++ b) (wait w y)) :
    Runs (full q K) (enter (dseek (mark 0) none))
      [] (frame x z a) b (wait (w+6*x.length) y) := by
  induction x generalizing z a w with
  | nil =>
    have e : z=[] := List.length_eq_zero_iff.mp (by simpa using h)
    subst z
    exact cont
  | cons t x ih =>
    rcases z with _|⟨c,_|⟨d,z⟩⟩
    · simp only [List.length_nil,List.length_cons] at h
      omega
    · simp only [List.length_cons,List.length_nil] at h
      omega
    simp only [List.length_cons] at h
    rw [frame,show w+6*(t::x).length = (w+6)+6*x.length by rw [List.length_cons]; omega]
    apply ih z (d::c::t::a) (w+6) (by omega)
    apply oneRow
    rw [foldBit]
    exact cont

theorem rotate (q : Q) (K : Backend Q) (z : Bits) (w : ℕ) (y : Bool)
    (h : z.length=2*n.size)
    (cont : Runs (full q K) (enter (endpoint q (mark n)))
      [] [] (woven n.bits z) (wait w y)) :
    Runs (full q K) (enter (dseek (mark 0) none))
      [] (frame n.bits z []) [] (wait (w+(6*n.size+1)) y) := by
  rw [show w+(6*n.size+1) = (w+1)+6*n.bits.length by rw [Nat.size_eq_bits_len]; omega]
  apply rows q K n.bits z [] [] (w+1) y (by rw [Nat.size_eq_bits_len,h])
  rw [restore,List.append_nil]
  exact Runs.getA (j := onD q (mark n)) rfl cont

def charge (n : ℕ) (work : Bits → ℕ) (z : Bits) := work z + (6*n.size+1)

theorem shut (q : Q) (K : Backend Q) (no : ¬ Eligible n) :
    Runs (full q K) (rd none) n.bits [] [] (Intake.trace n (fun _ => 6*n.size+1)) := by
  apply installed (dseek (mark 0) none) (table q K)
  intro z h
  change Runs (full q K) _ [] _ [] (wait (6*n.size+1) (test n z))
  rw [← Nat.zero_add (6*n.size+1)]
  apply rotate q K z 0 (test n z) h
  rw [blocked q z no]
  exact Runs.halt rfl

theorem port (q : Q) (K : Backend Q) (ok : Eligible n) (work : Bits → ℕ)
    (service : ∀ z : Bits, z.length=2*n.size →
      Runs (full q K) (enter (back q)) [] [] (woven n.bits z) (wait (work z) (test n z))) :
    Runs (full q K) (rd none) n.bits [] [] (Intake.trace n (charge n work)) := by
  apply installed (dseek (mark 0) none) (table q K)
  intro z h
  apply rotate q K z (work z) (test n z) h
  rw [routed q ok]
  exact service z h

theorem firstEdge (b : ℕ) (large : 65 ≤ b) (xs : List ℕ) (valid : path b xs) :
    12*b+4 < bill b xs 0 := by
  cases xs with
  | nil =>
    have low := valid.1
    simp at low
    omega
  | cons y ys =>
    have edge := valid.2 (b,y) (by simp [edges])
    have lb : 32 ≤ y-1+0 := by
      have step : b/2+2 ≤ y := edge.2.1
      omega
    have scale := Nat.mul_le_mul_left b lb
    change 12*b+4 < b*(y-1+0)+((edges y ys).map (fun e => e.1*(e.2-1+0))).sum
    omega

theorem fastStop (q : Q) (K : Backend Q) (no : ¬ Eligible n)
    (large : 65 ≤ n.size) (xs : List ℕ) (valid : path n.size xs) :
    Runs (full q K) (rd none) n.bits [] [] (Intake.trace n (fun _ => 6*n.size+1)) ∧
    ∀ c : Bits, (Intake.trace n (fun _ => 6*n.size+1)).time c + 1 < bill n.size xs 0 := by
  refine ⟨shut q K no,fun c => ?_⟩
  have v := verSteps (n := n) (fun _ => 6*n.size+1) c (limit := 6*n.size+1)
    (fun _ _ => Nat.le_refl _)
  have e := firstEdge n.size large xs valid
  omega

theorem generatorTime (work : Bits → ℕ) {z : Bits}
    (h : z ∈ (Intake.trace n (charge n work)).leaves) :
    (Intake.trace n (charge n work)).time z + z.length = work z + (14*n.size+3) := by
  have a := genSteps (charge n work) h
  unfold charge at *
  omega

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Turn
