import BitRace.GuardMachine

/-! Little-endian arithmetic used by the two-stack frame builder. -/
namespace BitRace.Frame

open StackSaving EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep

def val (l : Bits) := prepend l 0

theorem decode_bits (n : ℕ) : val n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit w n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    exact congrArg (Nat.bit w) ih

theorem val_cons (d : Bool) (ds : Bits) : val (d::ds) = 2 * val ds + d.toNat := by
  cases d <;> simp [val,prepend,Nat.bit]

theorem val_append (a b : Bits) : val (a++b) = val a + 2^a.length * val b := by
  induction a with
  | nil => simp [val, prepend]
  | cons d ds ih =>
    rw [List.cons_append,val_cons,val_cons,ih,List.length_cons,pow_succ]
    ring

theorem val_lt (a : Bits) : val a < 2^a.length := by
  induction a with
  | nil => exact Nat.zero_lt_one
  | cons d ds ih =>
    rw [val_cons,List.length_cons,pow_succ]
    have := Bool.toNat_lt d
    omega

theorem zero_last (a : Bits) : val (a ++ [false]) = val a := by
  rw [val_append,show val [false] = 0 from rfl,mul_zero,add_zero]

theorem parts {K : ℕ} (a b : Bits) (ha : a.length = K) :
    digit K (val (a++b)) = digit K (val a) ∧ val (a++b) / 2^K = val b := by
  have lt := val_lt a
  subst K
  rw [val_append,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt lt,zero_add]
  exact ⟨Fin.ext (Nat.add_mul_mod_self_left _ _ _),rfl⟩

def count (K : ℕ) (a : Bits) := a.length/K + 1

theorem blocks {K : ℕ} (hk : 0 < K) (n : ℕ) :
    count K (n.bits ++ [false]) = Marked.MontGuard.limbs n.size K := by
  simp only [count,List.length_append,List.length_cons,List.length_nil,Nat.size_eq_bits_len,
    Marked.MontGuard.limbs]
  rw [show n.size+K+1 = n.size+1+K by omega,Nat.add_div_right _ hk]

theorem count_step {K : ℕ} (hk : 0 < K) (a b : Bits) (ha : a.length = K) :
    count K (a++b) = count K b + 1 := by
  rw [count,List.length_append,ha,add_comm K,Nat.add_div_right _ hk,count]

theorem shrink {K x : ℕ} (h : x < 2^K) (c : Digit K) (s : ℕ) (hs : s ≤ 2^K) :
    (s*x+c.val)/2^K < 2^K := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have le := Nat.mul_le_mul hs (show x ≤ 2^K-1 by omega)
  have := c.isLt
  rw [Nat.mul_sub, Nat.mul_one] at le
  have lo : 2^K ≤ 2^K * 2^K := Nat.le_mul_of_pos_right _ (by positivity)
  omega

end BitRace.Frame


/-! The first half of frame preparation. Copy a tagged version of the
input onto the other stack, then read it back in low-to-high blocks.
One zero bit and one final block provide exactly the required padding. -/
namespace BitRace.Frame
open EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K : ℕ} {S : Type}

def buf (K : ℕ) (ds : Bits) : Buffer K :=
  if h : ds.length ≤ K then ⟨ds,h⟩ else ⟨[],by simp⟩

theorem buf_val {ds : Bits} (h : ds.length ≤ K) : (buf K ds).val = ds := by
  rw [buf,dite_eq_left h]

def blank (e : Lane K ≃ Column (width K)) (d : Ext K) (x : ℕ) : Column (wide K) :=
  d (e (lane K 0 0 x 0 0), digit K 0)

noncomputable section
inductive ReadPC (K : ℕ)
  | sep
  | pad
  | tag
  | pull
  | save (v : Bool)
  | mark
  | bottom
  | flag (ds : Buffer K)
  | read (ds : Buffer K)
  | write (more : Bool) (todo : Buffer (wide K))
  deriving Fintype
end

variable (e : Lane K ≃ Column (width K)) (d : Ext K)

def readStart (K : ℕ) : ReadPC K := .flag (buf K [])

def writing (more : Bool) (r : Bits) : ReadPC K := .write more (buf (wide K) r)
def emit (more : Bool) (l : Bits) : ReadPC K := writing more (blank e d (val l)).val

def takeBit (ds : Bits) (v : Bool) :=
  let l := ds ++ [v]
  if l.length = K then emit e d true l else .flag (buf K l)

def readCode (i : ReadPC K → S) (exit : S) : ReadPC K → Cmd S
  | .sep => .putB false (i .pad)
  | .pad => .putB false (i .tag)
  | .tag => .putB true (i .pull)
  | .pull => .getA (fun o => match o with
      | none => i .bottom
      | some w => i (.save w))
  | .save v => .putB v (i .mark)
  | .mark => .putB true (i .pull)
  | .bottom => .putA false (i (readStart K))
  | .flag ds => .getB (fun v => if v.getD false then i (.read ds) else i (emit e d false ds.val))
  | .read ds => .getB (fun v => i (takeBit e d ds.val (v.getD false)))
  | .write more r => match r.val with
      | [] => .putA true (if more then i (readStart K) else exit)
      | v::vs => .putA v (i (writing more vs))

variable {e d} {P : S → Cmd S} {i : ReadPC K → S} {exit : S}
  {u a b : Bits} {tree : Tree}

def Reader (P : S → Cmd S) (e : Lane K ≃ Column (width K)) (d : Ext K)
    (i : ReadPC K → S) (exit : S) := ∀ s, P (i s) = readCode e d i exit s

theorem writer (h : Reader P e d i exit) (more : Bool) (l : Bits) (hl : l.length ≤ wide K)
    (r : Runs P (if more then i (readStart K) else exit) u (true::(l.reverse ++ a)) b tree) :
    Runs P (i (writing more l)) u a b (timed (l.length+1) tree) := by
  induction l generalizing a with
  | nil =>
    rw [List.length_nil,timed_succ]
    exact .putA (by rw [h,writing,readCode,buf_val hl]) r
  | cons v l ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,timed_succ]
    exact .putA (by rw [h,writing,readCode,buf_val hl]) (ih (by simp at hl;omega) r)

def tagged : Bits → Bits → Bits
  | [], tail => tail
  | v::l, tail => true::v::tagged l tail

theorem tagged_tape (ds b : Bits) : tagged ds (false::b) = tape ds b := by
  induction ds <;> simp [tagged,tape, *]

theorem copy (h : Reader P e d i exit) (ds : Bits)
    (r : Runs P (i .bottom) u [] (tagged ds b) tree) :
    Runs P (i .pull) u ds.reverse b (timed (3*ds.length+1) tree) := by
  induction ds using List.reverseRecOn generalizing b with
  | nil =>
    rw [List.reverse_nil,List.length_nil,mul_zero,timed_succ]
    exact .getA (by rw [h,readCode]) r
  | append_singleton ds v ih =>
    have tp (w : Bits) : tagged (w++[v]) b = tagged w (true::v::b) := by
      induction w with
      | nil => rfl
      | cons a l q => simp [tagged,q]
    rw [tp] at r
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append,List.length_append,
      List.length_singleton,show 3*(ds.length+1)+1=3*ds.length+1+1+1+1 by omega,
      timed_succ,timed_succ,timed_succ]
    exact .getA (by rw [h,readCode]) (.putB (h (.save v)) (.putB (h .mark) (ih r)))

end BitRace.Frame
