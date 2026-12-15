import BitRace.WideSlotRace

/-! Block-major cyclic convolution. The modulus h is a fixed
parameter of the finite control. Reading a physical column still
costs every bit of all h slots. -/
namespace BitRace.PowerClass.Parallel
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep
open Shift.Packed
variable {K h : ℕ} [NeZero h]

abbrev Vector (h : ℕ) := ZMod h → ℕ
abbrev Chunk (h K : ℕ) := ZMod h → Digit K
abbrev Carry (h K : ℕ) := ZMod h → Fin (h*2^K)
abbrev Line (h K : ℕ) := (ZMod h → Shift.Cyclic.Cell K) × Digit K × Bool × Bool
def width (h K : ℕ) := h*(3*K+1)+K+2
abbrev Code (h K : ℕ) := Line h K ≃ Column (width h K)

theorem available (h K : ℕ) [NeZero h] : Nonempty (Code h K) := by
  classical
  apply Fintype.card_eq.mp
  have target : Fintype.card (Column (width h K)) = Fintype.card (Fin (width h K) → Bool) :=
    Fintype.card_congr (Equiv.vectorEquivFin Bool (width h K))
  rw [target,Fintype.card_fun]
  simp only [Line,Shift.Cyclic.Cell,Digit,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,ZMod.card]
  rw [width,pow_add,pow_add,mul_comm h _,pow_mul,pow_add,mul_comm 3 K,pow_mul]
  ring

abbrev Control (h K : ℕ) := Chunk h K × Carry h K × Chunk h K × Bool × Bool

noncomputable def init (h K : ℕ) [NeZero h] : Control h K :=
  (fun _ => 0,fun _ => ⟨0,Nat.mul_pos (NeZero.pos h) (by positivity)⟩,fun _ => 0,false,false)

def digitAt (K : ℕ) (x : Vector h) : Chunk h K := fun i => MulDigit.digit K (x i)
def numbers (x : Chunk h K) : Vector h := fun i => (x i).val
def divide (K : ℕ) (x : Vector h) : Vector h := fun i => x i/2^K

def cell (K : ℕ) (x y t : Vector h) (n m r : ℕ) : Line h K :=
  (fun i => (digit K (x i),digit K (y i),digit K (t i),false),
    digit K n,decide (m%2=1),decide (r%2=1))

def rows (e : Code h K) :
    ℕ → Vector h → Vector h → Vector h → ℕ → ℕ → ℕ → List (Column (width h K))
  | 0,_,_,_,_,_,_ => []
  | N+1,x,y,t,n,m,r => e (cell K x y t n m r) ::
      rows e N (divide K x) (divide K y) (divide K t) (n/2^K) (m/2) (r/2)

omit [NeZero h] in
theorem length (e : Code h K) (N n m r : ℕ) (x y t : Vector h) :
    (rows e N x y t n m r).length=N := by
  induction N generalizing x y t n m r <;> simp [rows, *]

def columnSum (a b : Chunk h K) (c : Carry h K) (t : Chunk h K) (j : ZMod h) :=
  (c j).val + (t j).val + cyc (numbers a) (numbers b) j

theorem carry_bound (a b : Chunk h K) (c : Carry h K) (t : Chunk h K) (j : ZMod h) :
    columnSum a b c t j / 2^K < h*2^K := by
  have first (i) : numbers a i ≤ 2^K-1 := Nat.le_pred_of_lt (a i).isLt
  have second (i) : numbers b i ≤ 2^K-1 := Nat.le_pred_of_lt (b i).isLt
  have sum := Shift.Packed.bound _ _ first second j
  have hp : 0 < h := NeZero.pos h
  have high := Nat.mul_le_mul_right (2^K-1) (show 1 ≤ h from hp)
  have cap := Nat.sub_add_cancel (show 1 ≤ 2^K from Nat.succ_le_of_lt (by positivity))
  have sq := congrArg (fun z => h*z^2) cap
  have prod := congrArg (fun z => h*z) cap
  rw [Nat.div_lt_iff_lt_mul (by positivity),columnSum]
  nlinarith only [sq,prod,cap,high,sum,(c j).isLt,(t j).isLt]

end BitRace.PowerClass.Parallel


/-! All h output coordinates are accumulated simultaneously.
The selected digit may be read late, since every earlier block
of every shifted multiplier is zero. -/
namespace BitRace.PowerClass.Parallel
open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit Shift.Packed
variable {K h : ℕ} [NeZero h]

def tick (q : Control h K) (l : Line h K) : Control h K × Line h K :=
  let (v,d,m,r) := l
  let a := if m then fun i => (v i).1 else q.1
  let y := fun i => (v i).2.1
  let sum := columnSum a y q.2.1 (fun i => (v i).2.2.1)
  let c : Carry h K := fun j =>
    ⟨sum j/2^K,carry_bound a y q.2.1 (fun i => (v i).2.2.1) j⟩
  ((a,c,y,m,r),fun j => ((v j).1,q.2.2.1 j,MulDigit.digit K (sum j),false),
    d,q.2.2.2.1,q.2.2.2.2)

def rule (e : Code h K) : Rule (Control h K) (width h K) :=
  fun q l => let z := tick q (e.symm l);(z.1,e z.2)

def held (q : Control h K) (x y : Vector h) (m : ℕ) (a : Vector h) :=
  ∀ i j, MulDigit.Ready (x i) (y j) m (q.1 i).val (a i) K

def sumAt (q : Control h K) (a y t : Vector h) : Vector h :=
  fun j => (q.2.1 j).val + t j + cyc a y j
def moved (q : Control h K) (y : Vector h) : Vector h :=
  fun j => (q.2.2.1 j).val + 2^K*y j

theorem split_sum (a y : Vector h) (K : ℕ) (j : ZMod h) :
    cyc a y j = cyc a (numbers (digitAt K y)) j + 2^K*cyc a (divide K y) j := by
  unfold cyc
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change a i * y (j-i)=a i*(y (j-i)%2^K)+2^K*(a i*(y (j-i)/2^K))
  linarith only [congrArg (a i*·) (Nat.mod_add_div (y (j-i)) (2^K))]

theorem read (q : Control h K) (x y t a : Vector h) (n m r : ℕ)
    (hr : held q x y m a) :
    let z := tick q (cell K x y t n m r)
    let chosen := if m%2=1 then digitAt K x else q.1
    held z.1 (divide K x) (divide K y) (m/2) a ∧
      ∀ j, cyc (numbers chosen) (numbers (digitAt K y)) j =
        cyc a (numbers (digitAt K y)) j := by
  dsimp only
  constructor
  · intro i j
    have e := (MulDigit.advance (hr i j)).2
    simp only [tick,cell,decide_eq_true_eq,divide]
    split <;> rename_i hm
    · rw [ite_eq_left hm] at e;exact e
    · rw [ite_eq_right hm] at e;exact e
  · intro j
    apply Finset.sum_congr rfl
    intro i _
    have e := (MulDigit.advance (hr i (j-i))).1
    split <;> rename_i hm
    · rw [ite_eq_left hm] at e;exact e
    · rw [ite_eq_right hm] at e;exact e

end BitRace.PowerClass.Parallel
