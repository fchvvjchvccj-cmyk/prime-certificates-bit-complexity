import Init

/-!
A redundant Montgomery bit step requiring only a neighbouring bit.
Each row stores a digit s in 0..3 and two ordinary source bits x,n.
The arithmetic argument works for all odd moduli, including composite
ones, and does not assume a trace came from any particular generator.
No claim about a compiled program, its clock, or primality is made.
-/

namespace BitRace.Replay.ProbeRedundant

structure Cell where
  s : Nat
  x : Nat
  n : Nat

abbrev Tape := List Cell

def view (f : Cell → Nat) : Tape → Nat
  | [] => 0
  | c :: cs => f c + 2 * view f cs

abbrev S := view Cell.s
abbrev X := view Cell.x
abbrev N := view Cell.n

def Allowed (c : Cell) := c.s ≤ 3 ∧ c.x ≤ 1 ∧ c.n ≤ 1

def Valid (cs : Tape) := ∀ c ∈ cs, Allowed c

def contribution (d q : Bool) (c : Cell) : Nat :=
  c.s + d.toNat * c.x + q.toNat * c.n

def peek (d q : Bool) (upper : Nat) : Tape → Nat
  | [] => upper
  | c :: _ => contribution d q c % 2

def lower (d q : Bool) (upper : Nat) : Tape → Tape
  | [] => []
  | c :: cs =>
    { c with s := contribution d q c / 2 + peek d q upper cs } :: lower d q upper cs

/-- Decide the cancellation bit at the genuine low end. -/
def quotient (d : Bool) (cs : Tape) : Bool := decide (peek d false 0 cs = 1)

def step (d : Bool) (cs : Tape) : Tape := lower d (quotient d cs) 0 cs

def runDigits : List Bool → Tape → Tape
  | [], cs => cs
  | d :: ds, cs => runDigits ds (step d cs)

def numeral : List Bool → Nat
  | [] => 0
  | d :: ds => d.toNat + 2 * numeral ds

variable {cs : Tape} {c : Cell} {upper : Nat}

theorem peek_bit (d q : Bool) (hu : upper ≤ 1) (ts : Tape) :
    peek d q upper ts ≤ 1 := by
  cases ts with
  | nil => exact hu
  | cons => simp only [peek]; omega

theorem digit_bound (d q : Bool) (a : Allowed c) :
    contribution d q c ≤ 5 := by
  unfold Allowed at a
  cases d <;> cases q <;> simp [contribution] <;> omega

theorem local_closed (d q : Bool) (a : Allowed c) (hu : upper ≤ 1) (ts : Tape) :
    Allowed { c with s := contribution d q c / 2 + peek d q upper ts } := by
  have le := digit_bound d q a
  have p := peek_bit d q hu ts
  exact ⟨by change contribution d q c / 2 + peek d q upper ts ≤ 3; omega,a.2⟩

theorem closed (d q : Bool) (hu : upper ≤ 1) (a : Valid cs) :
    Valid (lower d q upper cs) := by
  induction cs with
  | nil => exact a
  | cons c cs ih =>
    intro f hf
    rw [lower,List.mem_cons] at hf
    rcases hf with e | h
    · subst f
      exact local_closed d q (a c (by simp)) hu cs
    · exact ih (fun u e => a u (List.mem_cons_of_mem c e)) f h

theorem unchanged (d q : Bool) (upper : Nat) (ts : Tape) :
    X (lower d q upper ts) = X ts ∧ N (lower d q upper ts) = N ts ∧
    (lower d q upper ts).length = ts.length := by
  induction ts with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons c ts ih =>
    unfold X N at ih ⊢
    change c.x + 2*view Cell.x (lower d q upper ts) = c.x+2*view Cell.x ts ∧
      c.n + 2*view Cell.n (lower d q upper ts) = c.n+2*view Cell.n ts ∧
      (lower d q upper ts).length+1 = ts.length+1
    rw [ih.1,ih.2.1,ih.2.2]
    exact ⟨rfl,rfl,rfl⟩

theorem peek_append (d q : Bool) (u : Nat) (a b : Tape) :
    peek d q u (a ++ b) = peek d q (peek d q u b) a := by
  cases a <;> rfl

/-- Only one bit crosses a band. The uppermost band's outside bit is
zero; all others need the actual first bit of their following band. -/
theorem scatter (d q : Bool) (u : Nat) (a b : Tape) :
    lower d q u (a ++ b) =
    lower d q (peek d q u b) a ++ lower d q u b := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    rw [List.cons_append,lower,peek_append,ih,lower,List.cons_append]

theorem amount (d q : Bool) (ts : Tape) :
    view (contribution d q) ts = S ts + d.toNat * X ts + q.toNat * N ts := by
  induction ts with
  | nil => simp [view,S,X,N]
  | cons c ts ih =>
    unfold S X N at ih ⊢
    change contribution d q c + 2*view (contribution d q) ts =
      (c.s+2*view Cell.s ts) + d.toNat*(c.x+2*view Cell.x ts) +
      q.toNat*(c.n+2*view Cell.n ts)
    rw [ih]
    cases d <;> cases q <;> simp [contribution] <;> omega

theorem parity (d q : Bool) (ts : Tape) :
    peek d q 0 ts = view (contribution d q) ts % 2 := by
  cases ts with
  | nil => rfl
  | cons => simp only [peek,view]; omega

theorem clears (d : Bool) (odd : N cs % 2 = 1) :
    peek d (quotient d cs) 0 cs = 0 := by
  unfold quotient
  by_cases h : peek d false 0 cs = 1
  · rw [decide_eq_true h,parity,amount]
    rw [parity,amount] at h
    simp only [Bool.toNat_false,Nat.zero_mul,Nat.add_zero] at h
    simp only [Bool.toNat_true,Nat.one_mul]
    omega
  · rw [decide_eq_false h]
    have bound := peek_bit d false (by decide : 0 ≤ 1) cs
    omega

/-- Including the incoming high bit gives a composable telescoping identity. -/
theorem conserve (d q : Bool) (u : Nat) (ts : Tape) :
    2*S (lower d q u ts) + peek d q u ts =
      view (contribution d q) ts + u*2^ts.length := by
  induction ts with
  | nil => simp [lower,S,view,peek]
  | cons c ts ih =>
    change 2*(contribution d q c / 2 + peek d q u ts + 2*S (lower d q u ts)) +
      contribution d q c % 2 = contribution d q c + 2*view (contribution d q) ts +
        u * 2^(ts.length+1)
    rw [Nat.pow_succ,← Nat.mul_assoc]
    omega

theorem exact_step (d : Bool) (odd : N cs % 2 = 1) :
    2*S (step d cs) = S cs + d.toNat*X cs + (quotient d cs).toNat*N cs := by
  have e := conserve d (quotient d cs) 0 cs
  rw [clears d odd,amount,Nat.add_zero,Nat.zero_mul,Nat.add_zero] at e
  exact e

theorem bounded_step (d : Bool) (odd : N cs % 2 = 1)
    (x : X cs < N cs) (s : S cs < 2*N cs) :
    S (step d cs) < 2*N cs := by
  have h := exact_step d odd
  have a := Nat.mul_le_mul_right (X cs) d.toNat_le
  have b := Nat.mul_le_mul_right (N cs) (quotient d cs).toNat_le
  rw [Nat.one_mul] at a b
  omega


theorem merge (s r t d q f u x n y : Nat)
    (eq : t*y = r + f*x + u*n) (e : 2*r = s + d*x + q*n) :
    (t*2)*y = s + (d+2*f)*x + (q+2*u)*n := by
  rw [Nat.mul_comm t 2,Nat.mul_assoc,eq,Nat.add_mul,Nat.add_mul,
      Nat.mul_assoc 2 f,Nat.mul_assoc 2 u]
  omega

/-- One unsigned Montgomery multiplier. All its local digits remain
bounded and its one-bit quotient list represents a genuine small integer. -/
theorem multiply (ds : List Bool) (a : Valid cs) (odd : N cs % 2 = 1)
    (x : X cs < N cs) (s : S cs < 2*N cs) :
    Valid (runDigits ds cs) ∧ X (runDigits ds cs) = X cs ∧ N (runDigits ds cs) = N cs ∧
    (runDigits ds cs).length = cs.length ∧ S (runDigits ds cs) < 2*N cs ∧
    ∃ h, h < 2^ds.length ∧
      2^ds.length * S (runDigits ds cs) = S cs + numeral ds * X cs + h*N cs := by
  induction ds generalizing cs with
  | nil =>
    refine ⟨a,rfl,rfl,rfl,s,0,by decide,?_⟩
    simp [numeral,runDigits]
  | cons d ds ih =>
    have su : X (step d cs) = X cs ∧ N (step d cs) = N cs ∧
        (step d cs).length = cs.length := unchanged d _ 0 cs
    have safe : Valid (step d cs) := closed d _ (by decide : 0 ≤ 1) a
    have below := bounded_step d odd x s
    obtain ⟨ok,xx,nn,ll,ss,u,hu,eq⟩ := ih safe (by rw [su.2.1]; exact odd)
      (by rw [su.1,su.2.1]; exact x) (by rw [su.2.1]; exact below)
    rw [su.1,su.2.1] at eq
    rw [su.2.1] at ss
    refine ⟨ok,xx.trans su.1,nn.trans su.2.1,ll.trans su.2.2,ss,
      (quotient d cs).toNat+2*u,?_,?_⟩
    · rw [List.length_cons,Nat.pow_succ]
      have one := (quotient d cs).toNat_le
      omega
    · rw [List.length_cons,Nat.pow_succ,numeral,runDigits]
      exact merge _ _ _ _ _ _ _ _ _ _ eq (exact_step d odd)

/-- For a squaring layer started with S=0, the last correction uses
one of exactly six trial indices. The equality does not divide in a
ring or assume that the represented modulus is prime. -/
theorem square (ds : List Bool) (a : Valid cs) (odd : N cs % 2 = 1)
    (x : X cs < N cs) (s : S cs = 0) (digits : numeral ds = X cs) :
    ∃ h u v : Nat, h < 2^ds.length ∧ u < 6 ∧ v < N cs ∧
      v + N cs*u = S (runDigits ds cs) + 4*X cs ∧
      2^ds.length * (v + N cs*u) =
        X cs*X cs + h*N cs + 2^ds.length * (4*X cs) := by
  obtain ⟨_,_,_,_,limit,h,hh,eq⟩ := multiply ds a odd x (by omega)
  let val := S (runDigits ds cs) + 4*X cs
  have pos : 0 < N cs := by omega
  have hi : val / N cs < 6 := by
    rw [Nat.div_lt_iff_lt_mul pos]
    dsimp [val]
    omega
  refine ⟨h,val / N cs,val % N cs,hh,hi,Nat.mod_lt _ pos,Nat.mod_add_div _ _,?_⟩
  rw [Nat.mod_add_div]
  unfold val
  rw [Nat.mul_add,eq,s,digits,Nat.zero_add]

end BitRace.Replay.ProbeRedundant
