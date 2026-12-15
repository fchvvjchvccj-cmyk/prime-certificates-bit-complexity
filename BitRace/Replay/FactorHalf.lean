import BitRace.Replay.FactorClock

/-! 试除一对相同幂块时第四轨只累积一个块。
    末轮试除不足一对，用有限表取剩余重数的一半。 -/

namespace BitRace.Frame.Factor.Half
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K N x n t X q j k v i z : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
  {d : Mont.Ext K} {S : Type} {D A : Digit K}

def pairAt (D A : Digit K) : Reg K := (⟨.next,D,A⟩,0)

def lastAt (m : Digit K) : Reg K := (⟨.last,digit K (m.val^2),m⟩,0)

def pick (q : ℕ) (D z : Digit K) : Digit K :=
  digit K (q^(Nat.log q (Nat.gcd D.val z.val)/2))

def nextReg (q : ℕ) (D A : Digit K) (v : Reg K) : Reg K :=
  if v.2 = 0 then pairAt D A else lastAt (pick q D v.2)

def wire (q : ℕ) (D A : Digit K) (exit : S) : Place K → Place K ⊕ S
  | .done v => if v.1.mode = .last then .inr exit
      else .inl (.enter false (nextReg q D A v))
  | s => .inl s

def code (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (q : ℕ) (D A : Digit K) (exit : S) (L : S → Cmd S) : Place K ⊕ S → Cmd (Place K ⊕ S)
  | .inl s => command (runrule e d) (wire q D A exit) s
  | .inr s => Watch.lift (L s)

theorem pair_cycle (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (hD : 0 < D.val) (fit : A.val*t < (2^K)^N)
    (top : x/D.val < (2^K)^N) (n X : ℕ) :
    both (runrule e d) (pairAt D A) (candidate e d N n X x t D) =
      ((⟨.next,D,A⟩,digit K ((x/D.val)%D.val)),candidate e d N n X (x/D.val) (A.val*t) D) :=
  cycle_eq e d (N := N) (x := x) (y := x/D.val) (t := t) (n := n)
    ⟨.next,D,A⟩ 0 hD (Nat.zero_le _) fit top X

variable (exit : S) (L : S → Cmd S) {u a b : Bits} {tree : Tree}

theorem linked : Connected (code e d q D A exit L) (runrule e d) (wire q D A exit) := by
  intro s h
  cases s with
  | done v => exact (h v rfl).elim
  | _ => rfl

theorem resume {s : S} (r : Runs L s u a b tree) :
    Runs (code e d q D A exit L) (.inr s) u a b tree := by
  induction r with
  | halt h => exact .halt (by rw [code,h];rfl)
  | read h _ ih => exact .read (by rw [code,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [code,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [code,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [code,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [code,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [code,h];rfl) ih

theorem cycle {st w : Reg K} {U V : List (Row K)} (len : U.length = N)
    (h : both (runrule e d) st U = (w,V))
    (r : Runs (code e d q D A exit L) (wire q D A exit (.done w)) u (stack V a) b tree) :
    Runs (code e d q D A exit L) (wire q D A exit (.enter false st)) u (stack U a) b
      (timed (Sweep.cost (wide K) N) tree) := by
  rw [← len]
  apply both_runs (linked exit L) (q := st)
  rwa [h]

theorem final_pass {m : Digit K} (hm : 0 < m.val) (room : m.val^2 < 2^K)
    (fit : m.val*t < (2^K)^N) (top : x < (2^K)^N)
    (r : Runs L exit u (stack (sheet e d N x (x/m.val^2) n (m.val*t) 0 X) a) b tree) :
    Runs (code e d q D A exit L) (wire q D A exit (.enter false (lastAt m))) u
      (stack (candidate e d N n X x t D) a) b (timed (Sweep.cost (wide K) N) tree) := by
  have val : (digit K (m.val^2)).val = m.val^2 := Nat.mod_eq_of_lt room
  have h := cycle_eq e d (N := N) (x := x) (y := x/D.val) (t := t) (n := n)
    ⟨.last,digit K (m.val^2),m⟩ 0 (by rw [show (Task.den (⟨.last,digit K (m.val^2),m⟩ : Task K)) =
      digit K (m.val^2) from rfl,val];positivity) (Nat.zero_le _) fit top X
  apply cycle exit L (sheet_length ..) h
  change Runs (code e d q D A exit L) (.inr exit) u (stack (sheet e d N x (x/(digit K (m.val^2)).val)
    n (m.val*t) 0 X) a) b tree
  rw [val]
  exact resume exit L r

theorem pick_last (hD : 0 < D.val) (x : ℕ) :
    pick q D (digit K (x%D.val)) = digit K (q^(Nat.log q (Nat.gcd D.val x)/2)) := by
  have he : (digit K (x%D.val)).val = x%D.val :=
    Nat.mod_eq_of_lt ((Nat.mod_lt _ hD).trans D.isLt)
  rw [pick,he,Nat.gcd_rec D.val x,Nat.gcd_comm (x%D.val)]

end BitRace.Frame.Factor.Half
