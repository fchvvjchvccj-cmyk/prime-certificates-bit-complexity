import BitRace.Replay.StretchCircuit

/-! Scale an arbitrary canonical residue by one radix digit without
trial division of an unbounded integer. For each fixed digit q the
controller accumulates x*B + q*(R-n). The comparison of the outgoing
carry with q is exactly q*n ≤ x*B. All candidates fit the fixed
control and share the same sweep. -/
namespace BitRace.PowerClass.Stretch.Sparse.Roll
open Wheel
variable {K J x n R : ℕ}

structure State (K : ℕ) where
  last : Block K
  carry : Block K → Block K
  deriving Fintype

def start (K : ℕ) : State K := ⟨0,id⟩

def good (q : State K) := Finset.univ.filter fun i : Block K =>
  i.val ≤ q.last.val + (q.carry i).val

theorem inhabited (q : State K) : (good q).Nonempty :=
  ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.zero_le _⟩⟩

def select (q : State K) := (good q).max' (inhabited q)

theorem best {q : State K} {i : Block K}
    (choice : ∀ j, j ∈ good q ↔ j ≤ i) : select q=i := by
  apply le_antisymm
  · exact (choice _).mp (Finset.max'_mem _ _)
  · exact Finset.le_max' _ _ ((choice i).mpr le_rfl)

def cell (q : State K) (n i : Block K) :=
  (q.carry i).val + q.last.val + i.val*(2^K-1-n.val)

theorem bounded_cell (q : State K) (n i : Block K) : cell q n i / 2^K < 2^K := by
  let B := 2^K
  have pos : 0<B := by unfold B;positivity
  have lim := Nat.mul_le_mul (show i.val ≤ B-1 by have := i.isLt;unfold B;omega)
    (show B-1-n.val ≤ B-1 by omega)
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have sq : (B-1+1)*(B-1+1) = B*B := by rw [Nat.sub_add_cancel pos]
  change (q.carry i).val + q.last.val + i.val*(B-1-n.val)<B*B
  have t : q.last.val<B := q.last.isLt
  have l : (q.carry i).val<B := (q.carry i).isLt
  nlinarith only [l,t,sq,lim,Nat.sub_add_cancel pos]

def step (q : State K) (x n : Block K) : State K :=
  ⟨x,fun i => ⟨cell q n i/2^K,bounded_cell q n i⟩⟩

def price (J x n : ℕ) (q : State K) (i : Block K) :=
  (q.carry i).val + q.last.val + 2^K*x + i.val*((2^K)^J-1-n)

theorem peel (q : State K) (i : Block K) (x : ℕ) (fit : n<(2^K)^(J+1)) :
    let t := price (J+1) x n q i
    low K (cell q (low K n) i)=low K t ∧
      price J (x/2^K) (n/2^K) (step q (low K x) (low K n)) i = t/2^K := by
  let B := 2^K
  have pos : 0<B := by unfold B;positivity
  have neg := Offset.inverted (n:=n) pos (R:=B^J) (by unfold B;rwa [← pow_succ'])
  have eq : price (J+1) x n q i =
      cell q (low K n) i+B*(x+i.val*(B^J-1-n/B)) := by
    unfold price cell
    rw [pow_succ',neg]
    change _ = ((q.carry i).val+q.last.val+i.val*(B-1-n%B))+B*(x+i.val*(B^J-1-n/B))
    unfold B
    ring
  dsimp only
  rw [eq]
  refine ⟨Fin.ext (Nat.add_mul_mod_self_left _ _ _).symm,?_⟩
  rw [Nat.add_mul_div_left _ _ pos]
  change cell q (low K n) i/B+x%B+B*(x/B)+i.val*(B^J-1-n/B)=_
  rw [Nat.add_assoc _ (x%B),Nat.mod_add_div,Nat.add_assoc]

end BitRace.PowerClass.Stretch.Sparse.Roll

namespace BitRace.PowerClass.Stretch.Sparse.Roll
variable {K J n x : ℕ}

theorem intro_value (K x : ℕ) (i : Block K) (fit : n<(2^K)^J) :
    price J x n (start K) i = 2^K*x+i.val*((2^K)^J-n) := by
  rw [price,show (2^K)^J-n=1+((2^K)^J-1-n) by omega,Nat.mul_add,Nat.mul_one]
  simp only [start,id_eq,Fin.val_zero]
  omega

theorem chose (q : State K) (pos : 0<n) (fit : n<(2^K)^J) (bound : x<n)
    (h : ∀ i, q.last.val + (q.carry i).val =
       price J x n (start K) i/(2^K)^J) :
    (select q).val=2^K*x/n := by
  let r := 2^K*x
  have rmax : r/n < 2^K :=
    (Nat.div_lt_iff_lt_mul pos).mpr (Nat.mul_lt_mul_of_pos_left bound (by positivity))
  let t : Block K := ⟨r/n,rmax⟩
  suffices ht : select q = t from congrArg Fin.val ht
  apply best
  intro i
  rw [good,Finset.mem_filter,and_iff_right (Finset.mem_univ _),h,intro_value K x i fit,
    Nat.le_div_iff_mul_le (by positivity)]
  change i.val*(2^K)^J ≤ 2^K*x+i.val*((2^K)^J-n) ↔ i.val≤2^K*x/n
  rw [Nat.le_div_iff_mul_le pos]
  have eq := congrArg (i.val * ·) (Nat.sub_add_cancel fit.le)
  rw [Nat.mul_add] at eq
  omega

theorem quotient (q : State K) (pos : 0<n) (fit : n<(2^K)^J) (bound : x<n)
    (h : ∀ i, q.last.val + (q.carry i).val =
       price J x n (start K) i/(2^K)^J) :
    price J x n (start K) (select q) = (2^K*x)%n+(select q).val*(2^K)^J := by
  have d := Nat.mod_add_div (2^K*x) n
  have eq := congrArg ((select q).val * ·) (Nat.sub_add_cancel fit.le)
  rw [Nat.mul_add] at eq
  rw [← chose q pos fit bound h,mul_comm n] at d
  rw [intro_value K x _ fit]
  omega

end BitRace.PowerClass.Stretch.Sparse.Roll

/-! Both scaled registers are produced in lockstep. Neither a radix
power nor its residue is supplied as free input. Shift the payloads
by one digit, compare and reduce simultaneously, then reuse the same
control for the next digit. -/
namespace BitRace.PowerClass.Stretch.Sparse.Dual
open Wheel

structure State (K : ℕ) where
  left : Roll.State K
  right : Roll.State K
  mark : Bool
  first : Bool
  deriving Fintype

abbrev Mode (K : ℕ) := Option (Block K × Block K × Bool)

def init (K : ℕ) : State K := ⟨Roll.start K,Roll.start K,false,true⟩
variable {K J x y n m : ℕ}

def tick (q : State K) (w : Lane K) : State K :=
  let (x,y,_,n,_,m) := w
  ⟨Roll.step q.left x n,Roll.step q.right y n,m,false⟩

def write (q : State K) (w : Lane K) : Mode K → Lane K
  | none => w
  | some (i,j,reset) =>
    let (_,_,_,n,_,_) := w
    let u := low K (Roll.cell q.left n i)
    let v := low K (Roll.cell q.right n j)
    (u,v,u,n,0,if reset then q.first else q.mark)

def job (e : Wire K) (mode : Mode K) : Slide.Rule (State K) (5*K+1) where
  step q c :=
    let w := e.symm c
    (tick q w,some (e (write q w mode)))
  final _ := none

def mask (q : State K) (m : ℕ) (reset : Bool) :=
  if reset then q.first.toNat else q.mark.toNat+2*m

def pack (e : Wire K) (J x y n m : ℕ) := rows e J x y x n 0 m

def dest (e : Wire K) (J x y n m : ℕ) (q : State K) : Mode K → List (Column (5*K+1))
  | none => pack e J x y n m
  | some (i,j,reset) =>
    pack e J (Roll.price J x n q.left i) (Roll.price J y n q.right j) n (mask q m reset)

theorem flags (q : State K) (reset : Bool) (Kx : Lane K)
    (seen : Kx.2.2.2.2.2=bit m) :
    bit (mask q m reset)=(if reset then q.first else q.mark) ∧
      mask q m reset/2=mask (tick q Kx) (m/2) reset := by
  rcases Kx with ⟨_,_,_,_,_,v⟩
  change v=bit m at seen
  subst v
  cases reset with
  | false => exact ⟨(bit_inc q.mark m).1,(bit_inc q.mark m).2.trans (bit_lift m).symm⟩
  | true => exact ⟨flagmod _,flagdiv _⟩

theorem shape (e : Wire K) (q : State K) (mode : Mode K)
    (x y m : ℕ) (fit : n < (2^K)^(J+1)) :
    let c := col K x y x n 0 m
    dest e (J+1) x y n m q mode =
      e (write q c mode) ::
        dest e J (x/2^K) (y/2^K) (n/2^K) (m/2) (tick q c) mode := by
  cases mode with
  | none => simp only [dest,pack,rows,Nat.zero_div,write]
  | some w =>
    obtain ⟨i,j,r⟩ := w
    have fa := flags q r (col K x y x n 0 m) (m:=m) rfl
    have l := Roll.peel q.left i x fit
    have h := Roll.peel q.right j y fit
    dsimp only
    rw [dest,dest,pack,pack,rows,fa.2,Nat.zero_div]
    simp only [write,col,← l.1,← h.1,← l.2,← h.2,fa.1]
    rfl

theorem scan (e : Wire K) (q : State K) (mode : Mode K)
    (sx : x < (2^K)^J) (sy : y < (2^K)^J) (fit : n < (2^K)^J) (hm : m<2^J) :
    let v := Slide.flow (job e mode) q (pack e J x y n m)
    v.2=dest e J x y n m q mode ∧ v.1.mark.toNat=(q.mark.toNat+2*m)/2^J ∧
      (∀ i, v.1.left.last.val+(v.1.left.carry i).val=Roll.price J x n q.left i/(2^K)^J) ∧
      (∀ i, v.1.right.last.val+(v.1.right.carry i).val=Roll.price J y n q.right i/(2^K)^J) := by
  induction J generalizing x y n m q with
  | zero =>
    simp only [pow_zero] at fit sx sy hm
    refine ⟨by cases mode with
      | none => rfl
      | some v => rcases v with ⟨_,_,_⟩;rfl,?_,?_,?_⟩
    · simp [pack,rows,Slide.flow,show m=0 by omega]
    · intro i
      simp [pack,rows,Slide.flow,Roll.price,show x=0 by omega,add_comm]
    · intro i
      simp [pack,rows,Slide.flow,Roll.price,show y=0 by omega,add_comm]
  | succ J ih =>
    let c := col K x y x n 0 m
    have eq : (job e mode).step q (e c) =
        (tick q c,some (e (write q c mode))) := by simp [job]
    obtain ⟨same,flag,l,r⟩ := ih (tick q c)
      (divide_tail (by positivity) sx) (divide_tail (by positivity) sy)
      (divide_tail (by positivity) fit) (divide_tail (by decide) hm)
    have cols : pack e (J+1) x y n m =
        e c :: pack e J (x/2^K) (y/2^K) (n/2^K) (m/2) := by
      rw [pack,pack,rows,Nat.zero_div]
    dsimp only
    rw [cols,Slide.flow,eq]
    refine ⟨?_,?_,?_,?_⟩
    · rw [shape e q mode x y m fit]
      change e (write q c mode) :: (Slide.flow (job e mode) (tick q c) _).2=_
      rw [same]
    · rw [pow_succ' 2,← Nat.div_div_eq_div_mul,(bit_inc q.mark m).2]
      rw [show (tick q c).mark.toNat+2*(m/2)=m from bit_lift m] at flag
      exact flag
    · intro i
      have d := l i
      rw [show Roll.price J _ _ (tick q c).left i = _ from (Roll.peel q.left i x fit).2,
        Nat.div_div_eq_div_mul,← pow_succ'] at d
      exact d
    · intro i
      have d := r i
      rw [show Roll.price J _ _ (tick q c).right i = _ from (Roll.peel q.right i y fit).2,
        Nat.div_div_eq_div_mul,← pow_succ'] at d
      exact d

theorem same_pack (e : Wire K) (J x y n m i j : ℕ) :
    pack e J (x+i*(2^K)^J) (y+j*(2^K)^J) n m =
      pack e J x y n m := by
  induction J generalizing x y n m with
  | zero => rfl
  | succ J ih =>
    have h := ih (x/2^K) (y/2^K) (n/2^K) (m/2)
    unfold pack at h ⊢
    rw [rows,rows,Offset.div_lane,Offset.div_lane,Nat.zero_div,h,col,col,
      Offset.low_lane,Offset.low_lane]

def output (e : Wire K) (J x y n m : ℕ) (done : Bool) :=
  pack e J (2^K*x%n) (2^K*y%n) n (if done then 1 else 2*m)

def pick (q : State K) : Mode K :=
  some (Roll.select q.left,Roll.select q.right,q.mark)

theorem passes (e : Wire K) (pos : 0<n) (fit : n<(2^K)^J)
    (bx : x<n) (byy : y<n) (hm : m<2^J) :
    let f := pack e J x y n m
    let v := Slide.flow (job e none) (init K) f
    v.2=f ∧ v.1.mark.toNat=(2*m)/2^J ∧
    (Slide.flow (job e (pick v.1)) (init K) f).2=output e J x y n m v.1.mark := by
  let f := pack e J x y n m
  let v := Slide.flow (job e none) (init K) f
  have ax := bx.trans fit
  have ay := byy.trans fit
  obtain ⟨raw,flag,l,r⟩ := scan e (init K) none ax ay fit hm
  have lx := Roll.quotient v.1.left pos fit bx l
  have ly := Roll.quotient v.1.right pos fit byy r
  have recalc := (scan e (init K) (pick v.1) ax ay fit hm).1
  dsimp only [pick,dest] at recalc
  rw [show Roll.price J x n (init K).left _=_ from lx,
      show Roll.price J y n (init K).right _=_ from ly,same_pack] at recalc
  refine ⟨raw,?_,?_⟩
  · simpa only [init,Bool.toNat_false,zero_add] using flag
  · rw [output]
    have ma : mask (init K) m v.1.mark = if v.1.mark then 1 else 2*m := by
      cases v.1.mark <;> simp [mask,init]
    rw [ma] at recalc
    exact recalc

end BitRace.PowerClass.Stretch.Sparse.Dual
