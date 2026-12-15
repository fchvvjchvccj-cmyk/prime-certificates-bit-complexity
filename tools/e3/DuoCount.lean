import tools.e3.DuoReset

/-! 七位物理栈列，初始放三列高位空位，随后每次计数进位扩展时再添一列。 -/
namespace BitRace.Replay.Composite.DuoGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
open FactorGate (rem rem_bound rem_step bitTest spin Spin digitStep total sub small lo_iff lo_zero split_spin)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open BitRace.Focus.Sample

def data (x : Bool) := col x false false false false false
def pad := col false false false false false true

def memory (w : Bits) (p : ℕ) :=
  stack (w.map data ++ List.replicate (w.length+p) pad) []

def startRows (b : ℕ) := rows (width b) b 0 0 0 0 b.size

theorem empty_rows (p : ℕ) : rows p 0 0 0 0 0 0 = List.replicate p pad := by
  induction p with
  | zero => rfl
  | succ p ih => rw [rows,List.replicate_succ,← ih];rfl

theorem binary_rows (b p : ℕ) :
    rows (b.size+p) b 0 0 0 0 b.size=b.bits.map data ++ List.replicate p pad := by
  induction b using Nat.binaryRec' with
  | zero => rw [show Nat.size 0 = 0 by rfl,zero_add];exact empty_rows p
  | bit x n h ih =>
    rw [← Nat.size_eq_bits_len,Nat.bits_append_bit _ _ h,List.length_cons,Nat.size_eq_bits_len,
      Nat.succ_add,rows]
    have e : lo (Nat.bit x n) = x := by cases x <;> simp [lo,Nat.bit_val]
    have f : Nat.bit x n / 2 = n := by cases x <;> simp [Nat.bit_val];omega
    rw [e,f,List.map_cons,List.cons_append,← ih]
    rfl

theorem input_stack (b : ℕ) : memory b.bits 3 = stack (startRows b) [] := by
  rw [memory,startRows,width,show 2*b.size+3=b.size+(b.size+3) by omega,
    binary_rows,Nat.size_eq_bits_len]

inductive Load where
  | init | count | mark | take | flag | bit (u : Bool)
  | eat1 (u x : Bool) | eat2 (u x : Bool) | eat3 (u x : Bool)
  | eat4 (u x : Bool) | hold | undo | write7 (i : Fin 7)
  | write1 (i : Fin 7) | write2 (i : Fin 7) | write3 (i : Fin 7)
  | write4 (i : Fin 7) | write5 (i : Fin 7) | write6 (i : Fin 7)
  deriving Fintype

def next : Fin 7 → Load
  | 0 => .undo
  | 1 => .undo
  | 2 => .write1 1
  | 3 => .write1 2
  | 4 => .write1 5
  | 5 => .write1 6
  | _ => .count

def loader (q : S) (L : S → Cmd S) : Load ⊕ S → Cmd (Load ⊕ S)
  | .inl .init => .putB false (.inl (.write1 4))
  | .inl .count => .getA (fun t => if t.isSome then .inl .mark else .inr q)
  | .inl .mark => .putA false (.inl .take)
  | .inl .take => .getB fun _ => .inl .flag
  | .inl .flag => .getB fun v => .inl (.bit (v.getD false))
  | .inl (.bit f) => .getB fun v => .inl (.eat1 f (v.getD false))
  | .inl (.eat1 f x) => .getB fun _ => .inl (.eat2 f x)
  | .inl (.eat2 f x) => .getB fun _ => .inl (.eat3 f x)
  | .inl (.eat3 f x) => .getB fun _ => .inl (.eat4 f x)
  | .inl (.eat4 f x) => .getB fun _ => .inl
      (if f then .write1 3 else if x then .hold else .write1 1)
  | .inl .hold => .putA true (.inl .take)
  | .inl .undo => .getA fun v => if v=some true then .inl (.write1 0) else .inl .count
  | .inl (.write1 i) => .putB false (.inl (.write2 i))
  | .inl (.write2 i) => .putB false (.inl (.write3 i))
  | .inl (.write3 i) => .putB false (.inl (.write7 i))
  | .inl (.write7 i) => .putB false (.inl (.write4 i))
  | .inl (.write4 i) => .putB (decide (i.val=1)) (.inl (.write5 i))
  | .inl (.write5 i) => .putB (decide (2 ≤ i.val)) (.inl (.write6 i))
  | .inl (.write6 i) => .putB true (.inl (next i))
  | .inr s => mapped Sum.inr (L s)

variable {q : S}
abbrev unitStep (q : S) (L : S → Cmd S) (p : Load) (a v : Bits) (p' : Load) (a' v' : Bits) :=
  Step (loader q L) (.inl p) [] a v (.inl p') [] a' v'

def put (f x : Bool) (v : Bits) := true::f::x::false::false::false::false::v

theorem writing (i : Fin 7) (a v : Bits) : unitStep q L (.write1 i) a v (next i) a
    (put (decide (2 ≤ i.val)) (decide (i.val=1)) v) 7 := by
  intro t r
  exact .putB rfl (.putB rfl (.putB rfl (.putB rfl (.putB rfl (.putB rfl (.putB rfl r))))))

theorem taking (f x : Bool) (a v : Bits) : unitStep q L .take a (put f x v)
    (if f then .write1 3 else if x then .hold else .write1 1) a v 7 := by
  intro t r
  exact .getB rfl (.getB rfl (.getB rfl (.getB rfl (.getB rfl (.getB rfl (.getB rfl r))))))

def fee : Bits → ℕ
  | [] => 28
  | false::_ => 14
  | true::w => 16+fee w

theorem fee_eq (w : Bits) : fee w+14*w.length=14+16*trails w+14*(bump w).length := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp [bump,fee,trails];omega

theorem carrying (a w : Bits) (p : ℕ) :
    unitStep q L .take a (memory w (p+1)) .undo a (memory (bump w) (p+1)) (fee w) := by
  induction w generalizing a p with
  | nil =>
    let v := stack (List.replicate p pad) []
    have begin : unitStep q L .take a (memory [] (p+1)) (.write1 3) a v 7 := by
      simp only [memory,List.length_nil,zero_add,List.replicate_succ]
      exact taking true false a v
    have rest := ((begin.trans (writing 3 _ _)).trans (writing 2 _ _)).trans (writing 1 _ _)
    simp only [bump,fee,memory,List.length_cons,List.length_nil,show 1+(p+1)=p+1+1 by omega,
      List.replicate_succ]
    exact rest
  | cons x w ih =>
    have h : memory (x::w) (p+1) = put false x (memory w (p+1+1)) := by
      simp only [memory,List.length_cons,show w.length+1+(p+1)=w.length+(p+1+1) by omega];rfl
    rw [h]
    cases x
    · have r := (taking (q:=q) (L:=L) false false a (memory w (p+1+1))).trans (writing 1 _ _)
      simp only [memory,bump,List.length_cons,show w.length+1+(p+1)=w.length+(p+1+1) by omega] at *
      exact r
    · have r : unitStep q L .take a (put false true (memory w (p+1+1))) .take
          (true::a) (memory w (p+1+1)) 8 := by
        refine Step.trans (t:=1) (taking false true _ _) ?_
        intro t z
        exact .putA rfl z
      have endStep : unitStep q L .undo (true::a) (memory (bump w) (p+1+1)) .undo
          a (memory (bump (true::w)) (p+1)) 8 := by
        intro t z
        refine .getA rfl ?_
        apply writing 0
        simp only [memory,bump,List.length_cons,
          show (bump w).length+1+(p+1)=(bump w).length+(p+1+1) by omega] at *
        exact z
      rw [fee,show 16+fee w=8+fee w+8 by omega]
      exact (r.trans (ih _ _)).trans endStep

end BitRace.Replay.Composite.DuoGate
