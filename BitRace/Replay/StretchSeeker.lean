import BitRace.Replay.StretchVerdict

/-! A nonconstant candidate obtained directly from the modulus.
The first digit where n differs from 1 selects a radix power. There
is no external candidate and the number of scanned zeros is unbounded.
The stored sample is unrelated to this candidate. -/
namespace BitRace.PowerClass.Stretch.Sparse.Seek
open Wheel
variable {K J n x m : ℕ} {I : Type} {A : Adapter I K (5*K+1) m}

def tail (K : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | j+1,n => if n%2^K=0 then 2^K * tail K j (n/2^K) else 1

def seed (K J n : ℕ) (first : Bool) :=
  if first then
    match J with
    | 0 => 0
    | j+1 => if n%2^K=1 then 2^K * tail K j (n/2^K) else 1
  else tail K J n

theorem digit (K J n : ℕ) (first : Bool) :
    seed K (J+1) n first =
      if n%2^K=first.toNat then 2^K * tail K J (n/2^K) else 1 := by
  cases first <;> simp [seed,tail]

theorem cap (K J n : ℕ) : tail K J n≤n := by
  induction J generalizing n with
  | zero => exact Nat.zero_le _
  | succ J ih =>
    rw [tail]
    split
    · exact (Nat.mul_le_mul_left _ (ih _)).trans (Nat.mul_div_le n _)
    · rename_i neq
      apply Nat.pos_of_ne_zero
      intro hn
      exact neq (by simp [hn])

theorem proper (big : 1<n) (K J : ℕ) : seed K J n true < n := by
  cases J with
  | zero => simpa [seed] using Nat.lt_of_succ_lt big
  | succ J =>
    rw [digit]
    split
    · rename_i h
      have p := Nat.mod_add_div n (2^K)
      have c := Nat.mul_le_mul_left (2^K) (cap K J (n/2^K))
      simp only [Bool.toNat_true] at h
      omega
    · exact big

theorem shift {s : ℕ} (j : s<J) (odd : m%2^K≠0) :
    tail K J ((2^K)^s*m)=(2^K)^s := by
  induction s generalizing J with
  | zero =>
    cases J with
    | zero => omega
    | succ J => rw [pow_zero,one_mul,tail,ite_eq_right odd]
  | succ s ih =>
    cases J with
    | zero => omega
    | succ J =>
      rw [pow_succ',mul_assoc,tail,Nat.mul_mod_right,ite_eq_left rfl,
        Nat.mul_div_cancel_left _ (by positivity),ih (by omega)]

theorem selects {s : ℕ} (j : s+1<J) (base : 0<K) (odd : m%2^K≠0)
    (shape : n=1+(2^K)^(s+1)*m) :
    seed K J n true=(2^K)^(s+1) := by
  cases J with
  | zero => omega
  | succ J =>
    have lt := Nat.one_lt_two_pow base.ne'
    rw [shape,pow_succ',mul_assoc,digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,
      ite_eq_left (show 1=true.toNat from rfl),Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt lt,zero_add,
      shift (by omega) odd]

structure State (K : ℕ) where
  first : Bool
  active : Bool
  saved : Block K
  deriving Fintype

def base (q : State K) (J n : ℕ) := if q.active then seed K J n q.first else 0

def move (q : State K) (x n : Block K) : State K :=
  ⟨false,q.active && decide (n.val=q.first.toNat),if q.first then x else q.saved⟩

def mark (q : State K) (n : Block K) := q.active && decide (n.val≠q.first.toNat)

theorem send (hk : 0<K) (q : State K) (n x J : ℕ) :
    low K (base q (J+1) n)=low K (mark q (low K n)).toNat ∧
    base q (J+1) n/2^K = base (move q (low K x) (low K n)) J (n/2^K) := by
  have lt := Nat.one_lt_two_pow hk.ne'
  have ax : (low K n).val=n%2^K := rfl
  have clear (u : ℕ) : low K (2^K*u) = low K 0 := by
    apply Fin.ext
    change 2^K*u%(2^K)=0%(2^K)
    rw [Nat.mul_mod_right,Nat.zero_mod]
  cases active : q.active <;> by_cases z : n%2^K=q.first.toNat <;>
    simp [base,mark,move,active,digit,ax,z,clear,Nat.div_eq_of_lt lt,
      Nat.mul_div_cancel_left _ (by positivity : 0<2^K),show ∀ j t,seed K j t false=tail K j t by intros;rfl]

def enter (A : Adapter I K (5*K+1) m) (e : Wire K) :
    Slide.Rule (State K) (5*K+1) where
  step q c :=
    let d := A.pro.read c
    let v := low K (mark q d.1).toNat
    (move q d.2 d.1,some (e (v,low K q.first.toNat,v,d.1,0,q.first)))
  final _ := none

def fresh (K : ℕ) : State K := ⟨true,true,0⟩

theorem run (e : Wire K) (hk : 0<K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x)) (q : State K) :
    let r := Slide.flow (enter A e) q (Trim.frame A.raw J n x)
    r.2=Dual.pack e J (base q J n) q.first.toNat n q.first.toNat ∧
    r.1.saved=(if q.first ∧ 0<J then low K x else q.saved) := by
  induction J generalizing n x q with
  | zero => simp [Trim.frame,Slide.flow,Dual.pack,rows,enter]
  | succ J ih =>
    let u := move q (low K x) (low K n)
    let v := base q (J+1) n
    have digit : q.first.toNat/2^K=0 := Nat.div_eq_of_lt (by
      cases q.first with
      | false => exact Nat.two_pow_pos _
      | true => exact Nat.one_lt_two_pow hk.ne')
    have bit0 : bit q.first.toNat=q.first := by cases q.first <;> rfl
    have flag : q.first.toNat/2=0 := by cases q.first <;> rfl
    rw [Trim.frame] at src ⊢
    cases src with
    | cons h t =>
      obtain ⟨out,carry⟩ := send hk q n x J
      have step : (enter A e).step q (A.raw.write (low K n) (low K x)) =
          (u,some (e (col K v q.first.toNat v n 0 q.first.toNat))) := by
        simp only [enter,h,col,v,out,bit0]
        rfl
      obtain ⟨rest,last⟩ := ih t u
      dsimp only
      rw [Slide.flow,step]
      refine ⟨?_,?_⟩
      · change e _ :: (Slide.flow (enter A e) u _).2=_
        rw [rest,Dual.pack,Dual.pack,rows,digit,flag,Nat.zero_div,carry]
        rfl
      · change (Slide.flow (enter A e) u _).1.saved=_
        rw [last]
        simp [u,move]

end BitRace.PowerClass.Stretch.Sparse.Seek

/-! Load a bounded key from control, with no initial key on the stack.
All key values in the range use the same table. Then use the first
unequal radix digit to generate a base without a fixed upper bound. -/
namespace BitRace.PowerClass.Stretch.Sparse.Seek
open Wheel Replay
variable {K W J n x m : ℕ} {I S : Type} {A : Adapter I K (5*K+1) m}
    {e : Wire K} {C : S → Cmd S} {go : Bool → S} {w a b : Bits} {tree : Tree}

inductive Address (K W : ℕ) where
  | writer (u : Buffer W)
  | reader (c : Slide.PC (State K) (5*K+1))
  | ready (p : Atlas.PC K)
noncomputable section
local instance (q : ℕ) : Fintype (Buffer q) := (List.finite_length_le Bool q).fintype
deriving instance Fintype for Address
end

def emit (K W : ℕ) (xs : Bits) : Address K W :=
  if xs=[] then .reader (.start (fresh K))
  else .writer (BitRace.PowerClass.Stretch.bound W xs)

def code (A : Adapter I K (5*K+1) m) (e : Wire K) (f : Address K W → S)
    (go : Bool → S) : Address K W → Cmd S
  | .writer u => .putB (u.val.head?.getD false) (f (emit K W u.val.tail))
  | .reader c => Slide.code (enter A e) (f ∘ Address.reader)
      (fun q => f (.ready (.seed q.saved (Dual.main K)))) c
  | .ready p => Atlas.code A e (f ∘ Address.ready) go p

def Linked (C : S → Cmd S) (A : Adapter I K (5*K+1) m) (e : Wire K)
    (f : Address K W → S) (go : Bool → S) := ∀ t, C (f t)=code A e f go t

variable {f : Address K W → S}

theorem write (h : Linked C A e f go) (xs : Bits) (small : xs.length≤W)
    (r : Runs C (f (.reader (.start (fresh K)))) w a (xs.reverse ++ b) tree) :
    Runs C (f (emit K W xs)) w a b (timed xs.length tree) := by
  induction xs generalizing b with
  | nil => exact r
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    have u := ih (by rw [List.length_cons] at small;omega) (b:=x::b) r
    rw [emit,ite_eq_right (List.cons_ne_nil _ _),List.length_cons,timed_succ]
    exact .putB (by rw [h,code,value small];rfl) u

def cost (K J : ℕ) (key : Bits) :=
  4*key.length+2+(2*J+2)*Mont.cycle K J+(key.map (Pulse.fee K J)).sum

theorem engine [NeZero n] (h : Linked C A e f go) (hk : 0<K)
    (odd : Odd n) (pos : 1<n) (room : 3*n ≤ (2^K)^J) (size : 0<J)
    (stored : x<2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x)) (key : Bits)
    (short : 2*key.length+1≤W)
    (out : Runs C (go (Atlas.hit K J ((seed K J n true : ℕ) : ZMod n) key)) w
      (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs C (f (emit K W (word key.reverse).reverse)) w
      (stack (Trim.frame A.raw J n x) a) b (timed (cost K J key) tree) := by
  have atlas : Atlas.Linked C A e (f ∘ Address.ready) go := fun p => h (.ready p)
  have down := Atlas.load atlas odd pos room size stored (proper pos K J) key out
  let raw := Trim.frame A.raw J n x
  let v := Slide.flow (enter A e) (fresh K) raw
  let dst := Dual.pack e J (seed K J n true) 1 n 1
  obtain ⟨same,save⟩ := run e hk src (fresh K)
  have resume : v.1.saved=low K x := by simpa [v,raw,fresh,size] using save
  have length : raw.length=J := Trim.frame_length A.raw J n x
  have link : Slide.Linked C (enter A e) (f ∘ Address.reader)
      (fun q => f (.ready (.seed q.saved (Dual.main K)))) := fun q => h (.reader q)
  have step := Slide.stage (q:=fresh K) (next:=v.1) (x:=w) (a:=a) (b:=Drive.put key.reverse b)
    (tree:=timed (J*(2*Mont.cycle K J))
      (timed (2*key.length+1+(key.map (Pulse.fee K J)).sum)
        (timed (Mont.cycle K J) tree))) link raw dst (Prod.ext rfl same)
    ((show dst.length=J from len e _ _ _ _ _ _ _).trans length.symm)
    (by rw [resume];exact down)
  have take := write (w:=w) (a:=stack raw a) (b:=b) (tree:=timed (Mont.cycle K raw.length)
      (timed (J*(2*Mont.cycle K J))
        (timed (2*key.length+1+(key.map (Pulse.fee K J)).sum)
          (timed (Mont.cycle K J) tree)))) h (word key.reverse).reverse
    (by rw [List.length_reverse,word_size,List.length_reverse];exact short)
    (by rw [List.reverse_reverse];exact step)
  rw [List.length_reverse,word_size,List.length_reverse,length,← timed_add,← timed_add,
    ← timed_add,← timed_add] at take
  rw [show cost K J key=2*key.length+1+Mont.cycle K J+
    J*(2*Mont.cycle K J)+(2*key.length+1+(key.map (Pulse.fee K J)).sum)+Mont.cycle K J
    by unfold cost;ring]
  exact take

def program (A : Adapter I K (5*K+1) m) (e : Wire K) (W : ℕ) (exit : Bool → S) (L : S → Cmd S) :
    Address K W ⊕ S → Cmd (Address K W ⊕ S)
  | .inl q => code A e Sum.inl (Sum.inr ∘ exit) q
  | .inr s => embed Sum.inr (L s)

theorem finite (K W : ℕ) [Fintype S] : Nonempty (Fintype (Address K W ⊕ S)) :=
  ⟨inferInstance⟩

theorem raw [NeZero n] (e : Wire K) (hk : 0<K) (odd : Odd n) (pos : 1<n)
    (room : 3*n ≤ (2^K)^J) (size : 0<J) (stored : x<2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x)) (key : Bits)
    (short : 2*key.length+1≤W)
    (out : Runs C (go (Atlas.hit K J ((seed K J n true : ℕ) : ZMod n) key)) w
      (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs (program A e W go C) (.inl (emit K W (word key.reverse).reverse)) w
      (stack (Trim.frame A.raw J n x) a) b (timed (cost K J key) tree) :=
  engine (f:=Sum.inl) (go:=Sum.inr ∘ go) (fun _ => rfl) hk odd pos room size stored src key short
    (relocate (L:=program A e W go C) Sum.inr (fun _ => rfl) out)

theorem bound (K J : ℕ) (key : Bits) : cost K J key≤Atlas.charge K J key := by
  unfold cost Atlas.charge
  omega

end BitRace.PowerClass.Stretch.Sparse.Seek
