import BitRace.Replay.StretchGeom
import BitRace.Replay.StretchPrimePower

/-! A sound compositeness branch, not an acceptance rule.  Two
sweeps of one finite table, with the same unbounded radix source, use
nested keys a and aq.  On a prime modulus, a hit of the longer key
without a hit of the shorter key forces q to divide n-1, unless n=q.
A fixed streaming remainder check excludes both cases. -/
namespace BitRace.PowerClass.Stretch.Sparse.Fork
open Finset
variable {K J n h q : ℕ} {key wide : Bits}

theorem refine_sum {R : Type} [CommSemiring R] (x : R) (a b : ℕ) :
    (∑ i ∈ range (a*b),x^i) =
      (∑ i ∈ range a,x^i) * (∑ i ∈ range b,(x^a)^i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ,mul_add,← pow_mul]
    simp only [pow_add,← mul_sum]
    rw [mul_comm (x^(a*b))]

def exclude (r : ZMod q) := decide (r≠0 ∧ r≠1)

def reject (r : ZMod q) (small large : Bool) :=
  exclude r && (!small && large)

theorem sound [NeZero n] (odd : Odd n) (prime : q.Prime) (shape : nat wide=nat key*q)
    (x : ZMod n)
    (hit : reject (n : ZMod q) (Atlas.hit K J x key) (Atlas.hit K J x wide)=true) :
    ¬n.Prime := by
  intro hp
  let _ : Fact n.Prime := ⟨hp⟩
  simp only [reject,exclude,Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨⟨hn,hn1⟩,miss,ok⟩ := hit
  have l := (Atlas.sum_zero odd K J x wide).mp ok
  rw [shape,refine_sum] at l
  have no : ¬n∣q := by
    intro d
    have eq := ((Nat.dvd_prime prime).mp d).resolve_left hp.ne_one
    exact hn (eq ▸ ZMod.natCast_self q)
  rcases mul_eq_zero.mp l with short|long
  · have yes := (Atlas.sum_zero odd K J x key).mpr short
    simp [yes] at miss
  · have div := Atlas.exact_order hp prime no _ long
    have eq : ((n-1 : ℕ) : ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr div
    rw [Nat.cast_sub hp.one_lt.le,Nat.cast_one] at eq
    exact hn1 (sub_eq_zero.mp eq)

end BitRace.PowerClass.Stretch.Sparse.Fork


namespace BitRace.PowerClass.Stretch.Sparse.Fork
open Replay Wheel
variable {K J n x q m : ℕ} {I S : Type} {A : Adapter I K (5*K+1) m}
    {C : S → Cmd S} {go : ZMod q → S} {w a b : Bits} {tree : Tree}

abbrev State (q : ℕ) := ZMod q × ZMod q
abbrev Address (K q : ℕ) := Slide.PC (State q) (5*K+1)

def remainder (A : Adapter I K (5*K+1) m) (q : ℕ) :
    Slide.Rule (State q) (5*K+1) where
  step s c :=
    let d := (A.pro.read c).1
    ((s.1+s.2*(d.val : ZMod q),s.2*((2^K : ℕ) : ZMod q)),some c)
  final _ := none

theorem scan {cs : List (Column (5*K+1))}
    (src : Source A.pro J n x cs) (fit : n<(2^K)^J) (s : State q) :
    let v := Slide.flow (remainder A q) s cs
    v.2=cs ∧ v.1.1=s.1+s.2*(n : ZMod q) := by
  induction src generalizing s with
  | nil n x =>
    have z : n=0 := by rw [pow_zero] at fit;omega
    simp [Slide.flow,remainder,z]
  | @cons n x J c cs d _ ih =>
    let u : State q := (s.1+s.2*((n%2^K : ℕ) : ZMod q),s.2*((2^K : ℕ) : ZMod q))
    have step : (remainder A q).step s c=(u,some c) := by rw [remainder];simp only [d];rfl
    obtain ⟨keep,calcTail⟩ := ih (divide_tail (by positivity) fit) u
    dsimp only
    rw [Slide.flow,step]
    refine ⟨?_,?_⟩
    · change c::(Slide.flow (remainder A q) u cs).2=_
      rw [keep]
    · change (Slide.flow (remainder A q) u cs).1.1=_
      rw [calcTail]
      have t := congrArg (fun r : ℕ => (r : ZMod q)) (Nat.mod_add_div n (2^K))
      simp only [Nat.cast_add,Nat.cast_mul] at t
      dsimp only [u]
      rw [add_assoc,mul_assoc,← mul_add,t]

theorem stream {f : Address K q → S}
    (link : Slide.Linked C (remainder A q) f (go ∘ Prod.fst))
    (src : Source A.pro J n x (Trim.frame A.raw J n x)) (fit : n<(2^K)^J)
    (out : Runs C (go (n : ZMod q)) w (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs C (f (.start (0,1))) w (stack (Trim.frame A.raw J n x) a) b
      (timed (Mont.cycle K J) tree) := by
  let cs := Trim.frame A.raw J n x
  let v := Slide.flow (remainder A q) (0,1) cs
  obtain ⟨keep,total⟩ := scan src fit ((0,1) : State q)
  have eq : v.1.1=(n : ZMod q) := by simpa only [one_mul,zero_add] using total
  have proof := Slide.stage (q:=(0,1)) (next:=v.1) (x:=w) (a:=a) (b:=b) (tree:=tree)
    link cs cs (Prod.ext rfl keep) rfl (by change Runs C (go v.1.1) _ _ _ _;rw [eq];exact out)
  rw [show cs.length=J from src.length] at proof
  exact proof

end BitRace.PowerClass.Stretch.Sparse.Fork


namespace BitRace.PowerClass.Stretch.Sparse.Fork
open Wheel Replay
variable {K W J n x q m : ℕ} {I S : Type} {A : Adapter I K (5*K+1) m}
    {e : Wire K} {C : S → Cmd S} {go : Bool → S} {w a b : Bits} {tree : Tree}

inductive PC (K W q : ℕ) where
  | count (s : Address K q)
  | first (r : ZMod q) (s : Seek.Address K W)
  | second (r : ZMod q) (z : Bool) (s : Seek.Address K W)
section
noncomputable instance [NeZero q] : Fintype (PC K W q) := by
  let L := Address K q ⊕ (ZMod q × Seek.Address K W) ⊕ (ZMod q × Bool × Seek.Address K W)
  let g : L → PC K W q := fun s => match s with
    | .inl u => .count u
    | .inr (.inl (r,u)) => .first r u
    | .inr (.inr (r,z,u)) => .second r z u
  let h : PC K W q → L := fun s => match s with
    | .count u => .inl u
    | .first r u => .inr (.inl (r,u))
    | .second r z u => .inr (.inr (r,z,u))
  exact Fintype.ofEquiv L ⟨g,h,by rintro (u|⟨r,u⟩|⟨r,z,u⟩) <;> rfl,by intro s;cases s <;> rfl⟩
end

def launch (K W : ℕ) (key : Bits) := Seek.emit K W (word key.reverse).reverse

def code (A : Adapter I K (5*K+1) m) (e : Wire K) (f : PC K W q → S)
    (go : Bool → S) (key wide : Bits) : PC K W q → Cmd S
  | .count s => Slide.code (remainder A q) (f ∘ PC.count)
      (fun r => f (.first r.1 (launch K W key))) s
  | .first r s => Seek.code A e (f ∘ PC.first r)
      (fun z => f (.second r z (launch K W wide))) s
  | .second r z s => Seek.code A e (f ∘ PC.second r z) (go ∘ reject r z) s

def program (A : Adapter I K (5*K+1) m) (e : Wire K) (W q : ℕ)
    (key wide : Bits) (go : Bool → S) (C : S → Cmd S) :
    PC K W q ⊕ S → Cmd (PC K W q ⊕ S)
  | .inl s => code A e Sum.inl (Sum.inr ∘ go) key wide s
  | .inr s => embed Sum.inr (C s)

def test (K J q n : ℕ) [NeZero n] (key wide : Bits) :=
  let x := ((Seek.seed K J n true : ℕ) : ZMod n)
  reject (n : ZMod q) (Atlas.hit K J x key) (Atlas.hit K J x wide)

def bill (K J : ℕ) (key wide : Bits) :=
  Mont.cycle K J + (Seek.cost K J key + Seek.cost K J wide)

theorem finite (K W q : ℕ) [NeZero q] [Fintype S] : Nonempty (Fintype (PC K W q ⊕ S)) :=
  ⟨inferInstance⟩


theorem machine [NeZero n] (e : Wire K) (hk : 0<K) (odd : Odd n) (pos : 1<n)
    (room : 3*n ≤ (2^K)^J) (size : 0<J) (stored : x<2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x)) (key wide : Bits)
    (left : 2*key.length+1≤W) (right : 2*wide.length+1≤W)
    (out : Runs C (go (test K J q n key wide)) w
      (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs (program A e W q key wide go C) (.inl (.count (.start (0,1)))) w
      (stack (Trim.frame A.raw J n x) a) b (timed (bill K J key wide) tree) := by
  let r := (n : ZMod q)
  let base := (Seek.seed K J n true : ZMod n)
  let z := Atlas.hit K J base key
  let T := program A e W q key wide go C
  let addr : PC K W q → PC K W q ⊕ S := Sum.inl
  let h₁ := fun u => addr (.first u (launch K W key))
  let h₂ := fun y => addr (.second r y (launch K W wide))
  have back : Seek.Linked T A e (addr ∘ PC.second r z) (Sum.inr ∘ go ∘ reject r z) :=
    fun t => rfl
  have front : Seek.Linked T A e (addr ∘ PC.first r) h₂ := fun t => rfl
  have count : Slide.Linked T (remainder A q) (addr ∘ PC.count) (h₁ ∘ Prod.fst) :=
    fun t => rfl
  have last := Seek.engine (tree:=tree) (w:=w) (a:=a) (b:=b) back hk odd pos room size
    stored src wide right (relocate (L:=T) Sum.inr (fun _ => rfl) out)
  have next := Seek.engine front hk odd pos room size stored src key left last
  have start := stream count src (by omega) next
  rw [bill,timed_add,timed_add]
  exact start

theorem safe [NeZero n] (odd : Odd n) (prime : q.Prime) (key wide : Bits)
    (shape : nat wide=nat key*q) (hit : test K J q n key wide=true) : ¬n.Prime :=
  sound odd prime shape _ hit

end BitRace.PowerClass.Stretch.Sparse.Fork


namespace BitRace.PowerClass.Stretch.Sparse.Fork
open Exchange Nineteen
variable {K J n : ℕ}

theorem price (K J : ℕ) (key wide : Bits) (bound : key.length+wide.length≤40) :
    bill K J key wide ≤ 5*nineteen K J := by
  have dom : 3*key.length*J+8*key.length+2*J+2+
      (3*wide.length*J+8*wide.length+2*J+2)+1 ≤ 124*J+325 := by
    have lead := Nat.mul_le_mul_right J (Nat.mul_le_mul_left 3 bound)
    rw [mul_add,add_mul] at lead
    omega
  have total := Nat.mul_le_mul_right (Mont.cycle K J) dom
  rw [add_mul,add_mul,one_mul] at total
  have lead : bill K J key wide ≤ 254+(124*J+325)*Mont.cycle K J := by
    have h := (Seek.bound K J key).trans (Atlas.raw_price K J key)
    have g := (Seek.bound K J wide).trans (Atlas.raw_price K J wide)
    unfold bill
    omega
  refine lead.trans ?_
  rw [nineteen_eq,Mont.cycle]
  exact (Nat.le_add_right _ ((2160*K+778)*J^2+(9310*K+2994)*J+(10540*K+2606))).trans_eq
    (by ring)

theorem cap (hk : 16384≤K) (hb : 8*K ≤ n.size) (size : J=(n.size+K+1)/K)
    (key wide : Bits) (bound : key.length+wide.length≤40) {t : ℕ} (paid : t≤n.size^2/400) :
    Belt.time K J n (bill K J key wide+t) ≤ 16*n.size^2/25 := by
  have safe := price K J key wide bound
  have room := Belt.reserve hk hb size
  apply (Belt.exact_cap hk hb size _).mpr
  intro _
  unfold Belt.residual Mux.space
  omega

end BitRace.PowerClass.Stretch.Sparse.Fork
