import BitRace.PackedRace

/-! Three tracks and a travelling mark. The complement of the
target occupies the accumulator track on input. A preparatory
sweep selects the first digit and remembers the high limb of y. -/
namespace BitRace.PowerClass.Shift.Cyclic
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep

abbrev Cell (K : ℕ) := Digit K × Digit K × Digit K × Bool
def span (K : ℕ) := 3*K+1

theorem codec (K : ℕ) : Nonempty (Cell K ≃ Column (span K)) := by
  apply Fintype.card_eq.mp
  have he : Fintype.card (Column (span K)) = Fintype.card (Fin (span K) → Bool) :=
    Fintype.card_congr (Equiv.vectorEquivFin Bool (span K))
  rw [he, Fintype.card_fun]
  simp only [Cell, Digit, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,← mul_assoc]
  rw [span,pow_succ,mul_comm 3 K,pow_mul]
  ring

inductive Phase where
  | prepare
  | body
  | last
  | settle
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.prepare,.body,.last,.settle},by intro p;cases p <;> simp⟩

structure Reg (K : ℕ) where
  phase : Phase
  factor : Digit K
  carry : Digit K
  prev : Digit K
  high : Digit K
  pick : Digit K
  mark : Bool
  agree : Bool

instance (K : ℕ) : Fintype (Reg K) :=
  Fintype.ofEquiv (Phase × Digit K × Digit K × Digit K × Digit K × Digit K × Bool × Bool)
    { toFun := fun (ph,a,b,c,d,e,m,z) => ⟨ph,a,b,c,d,e,m,z⟩
      invFun := fun q => (q.phase,q.factor,q.carry,q.prev,q.high,q.pick,q.mark,q.agree)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {K : ℕ}

def cell (K x y t m : ℕ) : Cell K :=
  (digit K x,digit K y,digit K t,decide (m%2=1))

def strip (e : Cell K ≃ Column (span K)) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List (Column (span K))
  | 0,_,_,_,_ => []
  | n+1,x,y,t,m =>
      e (cell K x y t m) :: strip e n (x/2^K) (y/2^K) (t/2^K) (m/2)

theorem length_strip (e : Cell K ≃ Column (span K)) (n x y t m : ℕ) :
    (strip e n x y t m).length=n := by
  induction n generalizing x y t m <;> simp [strip, *]

def step (q : Reg K) (col : Cell K) : Reg K × Cell K :=
  let (x,y,t,m) := col
  let s := q.carry.val+t.val+q.factor.val*y.val
  let v := if q.phase=.prepare then y else q.prev
  let a := if m then x else q.pick
  let r := digit K s
  (⟨q.phase,q.factor,digit K (s/2^K),y,v,a,m,q.agree && decide (r.val+1=2^K)⟩,
    x,v,r,q.mark)

def gate (e : Cell K ≃ Column (span K)) : Rule (Reg K) (span K) :=
  fun q col => let r := step q (e.symm col); (r.1,e r.2)

def emit (q : Reg K) (y : ℕ) := if q.phase=.prepare then y else q.prev.val+2^K*y
def total (q : Reg K) (y t : ℕ) := q.carry.val+t+q.factor.val*y
def send (q : Reg K) (m : ℕ) := q.mark.toNat+2*m

theorem push_digit (d : Digit K) (y : ℕ) :
    digit K (d.val+2^K*y)=d ∧ (d.val+2^K*y)/2^K=y := by
  constructor
  · exact Fin.ext ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt d.isLt))
  · rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt d.isLt,zero_add]

theorem push_mark (q : Reg K) (m : ℕ) :
    decide (send q m%2=1)=q.mark ∧ send q m/2=m := by
  rw [send,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Bool.toNat_lt _),
    Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (Bool.toNat_lt _),zero_add]
  simp

theorem sum_step (q : Reg K) (y t : ℕ) :
    let s := q.carry.val + t%2^K + q.factor.val*(y%2^K)
    total q y t % 2^K = s % 2^K ∧
    total q y t / 2^K = (digit K (s/2^K)).val+t/2^K+q.factor.val*(y/2^K) := by
  let B := 2^K
  have pos : 0 < B := by unfold B;positivity
  let s := q.carry.val+t%B+q.factor.val*(y%B)
  have eq : total q y t = s+B*(t/B+q.factor.val*(y/B)) := by
    unfold total s
    linarith only [Nat.mod_add_div t B,congrArg (q.factor.val*·) (Nat.mod_add_div y B)]
  have le : s/B < B := (Nat.div_lt_iff_lt_mul pos).mpr (carry_fits _ _ _ _)
  change total q y t%B = s%B ∧ total q y t/B=s/B%B+t/B+q.factor.val*(y/B)
  rw [eq,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ pos,Nat.mod_eq_of_lt le,add_assoc]
  exact ⟨rfl,rfl⟩

end BitRace.PowerClass.Shift.Cyclic


/-! All values below denote natural numbers. The only
truncation in a cell update is the low K-bit digit. -/
namespace BitRace.PowerClass.Shift.Cyclic
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep
variable {K n : ℕ}

theorem send_step (K m : ℕ) (q : Reg K) (x y t : ℕ) :
    send (step q (cell K x y t m)).1 (m/2) = send q m/2 := by
  rw [(push_mark q m).2]
  change (decide (m%2=1)).toNat + 2*(m/2) = m
  have := Nat.mod_add_div m 2
  have := Nat.mod_lt m (by decide : 0<2)
  by_cases e : m%2=1 <;> simp [e] <;> omega

theorem cell_spec (q : Reg K) (x y t m : ℕ) :
    let r := step q (cell K x y t m)
    r.2 = cell K x (emit q y) (total q y t) (send q m) ∧
    r.1.phase=q.phase ∧ r.1.factor=q.factor ∧
    emit r.1 (y/2^K)=emit q y / 2^K ∧
    total r.1 (y/2^K) (t/2^K)=total q y t / 2^K ∧
    r.1.high.val=emit q y % 2^K ∧
    r.1.pick=(if m%2=1 then digit K x else q.pick) ∧
    (r.1.agree=true ↔ q.agree=true ∧ total q y t % 2^K + 1 = 2^K) := by
  obtain ⟨low,high⟩ := sum_step q y t
  have value : digit K (total q y t) =
      digit K (q.carry.val+t%2^K+q.factor.val*(y%2^K)) := Fin.ext low
  have out : digit K (emit q y) = (if q.phase=.prepare then digit K y else q.prev) := by
    unfold emit
    split
    · rfl
    · exact (push_digit _ _).1
  dsimp only
  refine ⟨?_,rfl,rfl,?_,high.symm,?_,?_,?_⟩
  · rw [show cell K x (emit q y) (total q y t) (send q m) =
      (digit K x,digit K (emit q y),digit K (total q y t),decide (send q m%2=1)) from rfl,
      value,out,(push_mark q m).1]
    rfl
  · change (if q.phase=.prepare then y/2^K else y%2^K + 2^K*(y/2^K)) = emit q y / 2^K
    unfold emit
    split
    · rfl
    · rw [Nat.mod_add_div,(push_digit _ _).2]
  · exact congrArg Fin.val out.symm
  · simp only [step,cell,decide_eq_true_eq]
  · change (q.agree && decide (_+1=2^K)) = true ↔ _
    rw [Bool.and_eq_true,decide_eq_true_eq,low]
    rfl

theorem ones_step {B T : ℕ} (pos : 0 < B) (n : ℕ) :
    T%B+1=B ∧ T/B%B^n+1=B^n ↔ T%B^(n+1)+1=B^(n+1) := by
  have a := Nat.mod_lt T pos
  have b := Nat.mod_lt (T/B) (pow_pos pos n)
  rw [pow_succ',Nat.mod_mul]
  constructor
  · rintro ⟨u,v⟩
    nlinarith
  · intro e
    have p := Nat.mul_le_mul_left B b
    have q := Nat.mul_le_mul_left B (show T/B%B^n+1 ≤ B^n from b)
    constructor <;> nlinarith

end BitRace.PowerClass.Shift.Cyclic


/-! A complete sweep performs one multiply-add with an
end-around carry, rotates the multiplier, and selects the next
digit in parallel on the same three tracks. -/
namespace BitRace.PowerClass.Shift.Cyclic
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep
variable {K : ℕ}

theorem pass (e : Cell K ≃ Column (span K)) (q : Reg K) (n x y t m : ℕ) :
    let v := walk (gate e) q (strip e n x y t m)
    let T := total q y t
    let B := 2^K
    v.2 = strip e n x (emit q y) T (send q m) ∧
    v.1.phase=q.phase ∧
    (v.1.mark=true ↔ send q m / 2^n % 2=1) ∧
    v.1.carry.val + t/B^n+q.factor.val*(y/B^n) = T/B^n ∧
    (v.1.agree=true ↔ q.agree=true ∧ T % B^n + 1=B^n) := by
  induction n generalizing q x y t m with
  | zero =>
    simp [strip,walk,send,total,Nat.mod_one,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Bool.toNat_lt _)]
  | succ n ih =>
    let r := step q (cell K x y t m)
    have go : gate e q (e (cell K x y t m)) = (r.1,e r.2) := by simp [gate,r]
    obtain ⟨out,ph,fac,rot,add,_,_,yes⟩ := cell_spec q x y t m
    obtain ⟨cols,mode,mark,carry,agree⟩ := ih r.1 (x/2^K) (y/2^K) (t/2^K) (m/2)
    rw [show emit r.1 (y/2^K)=_ from rot,show total r.1 (y/2^K) (t/2^K)=_ from add,
      show send r.1 (m/2)=_ from send_step K m q x y t] at cols
    rw [show send r.1 (m/2)=_ from send_step K m q x y t,
      Nat.div_div_eq_div_mul,← pow_succ'] at mark
    rw [show r.1.factor=q.factor from fac,show total r.1 (y/2^K) (t/2^K)=_ from add] at carry
    rw [show total r.1 (y/2^K) (t/2^K)=_ from add,show r.1.agree=true ↔ _ from yes,
      and_assoc,ones_step (by positivity)] at agree
    simp only [strip,walk,go]
    refine ⟨?_,mode.trans ph,mark,?_,agree⟩
    · rw [cols,show r.2=_ from out]
    · rw [pow_succ' (2^K),← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul]
      exact carry

end BitRace.PowerClass.Shift.Cyclic


/-! Endpoints of the simultaneous data and marker scans. -/
namespace BitRace.PowerClass.Shift.Cyclic
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep
variable {K n i : ℕ}

def top (B n t : ℕ) := t / B^(n-1) % B

theorem scanned (e : Cell K ≃ Column (span K)) (q : Reg K) (n x y t m : ℕ) :
    let v := (walk (gate e) q (strip e n x y t m)).1
    (m=0 → v.pick=q.pick) ∧
    (∀ i < n, m=2^i → v.pick.val=x/(2^K)^i%2^K) ∧
    (0 < n → v.high.val=top (2^K) n (emit q y)) := by
  induction n generalizing q x y t m with
  | zero => simp [strip,walk]
  | succ n ih =>
    let r := step q (cell K x y t m)
    have go : gate e q (e (cell K x y t m)) = (r.1,e r.2) := by simp [gate,r]
    obtain ⟨_,_,_,turn,_,high,choice,_⟩ := cell_spec q x y t m
    have pick : r.1.pick = (if m%2=1 then digit K x else q.pick) := choice
    obtain ⟨still,found,last⟩ := ih r.1 (x/2^K) (y/2^K) (t/2^K) (m/2)
    simp only [strip,walk,go]
    refine ⟨?_,?_,?_⟩
    · intro z
      rw [still (by omega),pick,ite_eq_right (by omega)]
    · intro i hi eq
      cases i with
      | zero =>
        rw [pow_zero] at eq
        rw [still (by omega),pick,ite_eq_left (by omega),pow_zero,Nat.div_one]
        rfl
      | succ i =>
        rw [pow_succ] at eq
        have he : m/2=2^i := by omega
        rw [found i (by omega) he,Nat.div_div_eq_div_mul,← pow_succ']
    · intro _
      rcases n with _|n
      · simp only [strip,walk,top,Nat.sub_self,pow_zero,Nat.div_one]
        exact high
      · rw [last (by omega),top,top,show emit r.1 (y/2^K)=_ from turn,Nat.div_div_eq_div_mul]
        simp only [Nat.add_sub_cancel,← pow_succ']

theorem chop (e : Cell K ≃ Column (span K)) (n x y t m : ℕ) :
    strip e n x (y%(2^K)^n) (t%(2^K)^n) (m%2^n)=strip e n x y t m := by
  induction n generalizing x y t m with
  | zero => rfl
  | succ n ih =>
    rw [strip,strip,pow_succ' (2^K),pow_succ' 2,
      Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,ih]
    simp only [cell,digit,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

end BitRace.PowerClass.Shift.Cyclic
