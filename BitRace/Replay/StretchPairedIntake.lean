import BitRace.Replay.StretchPairedCoupled
import BitRace.Replay.Core

/-!
Fixed finite control for the double-coin input prelude. Each input bit x
is read and pushed, then two independent choices c,d are taken and pushed.
After the terminal read, the most recent frame d,c,x is on top of A.
No data are discarded from either stack. In the replay semantics the prelude
costs six instructions per row and one at EOF. Generator emission is extra.
The terminal arithmetic below is a specification, not a free instruction.
The backend must supply Runs at every correctly loaded stack, with its own
charged work. This file does not assert that such a backend has been built.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Intake

open Finset Replay Coupled

variable {Q S : Type} {n p : ℕ}

abbrev Desk (Q : Type) := Option Bool ⊕ Option Bool ⊕ Option Bool ⊕ Q

def rd (u : Option Bool) : Desk Q := .inl u
def left (u : Option Bool) : Desk Q := .inr (.inl u)
def right (u : Option Bool) : Desk Q := .inr (.inr (.inl u))
def enter (q : Q) : Desk Q := .inr (.inr (.inr q))

def route (q : Q) : Option Bool → Desk Q
  | none => enter q
  | some x => rd (some x)

def code (q : Q) (K : Q → Cmd (Desk Q)) : Desk Q → Cmd (Desk Q)
  | .inl none => .read (route q)
  | .inl (some x) => .putA x (left none)
  | .inr (.inl none) => .toss (fun c => left (some c))
  | .inr (.inl (some c)) => .putA c (right none)
  | .inr (.inr (.inl none)) => .toss (fun d => right (some d))
  | .inr (.inr (.inl (some d))) => .putA d (rd none)
  | .inr (.inr (.inr s)) => K s

theorem addresses [Fintype Q] :
    ∃ k : ℕ, ∃ e : Replay.Addr (Desk Q) ≃ Fin (k+1), e (active (rd none)) = 0 :=
  Replay.addresses (rd none)

def frame : Bits → Bits → Bits → Bits
  | x::xs,c::d::z,a => frame xs z (d::c::x::a)
  | _,_,a => a

def unpack : Bits → Bits × Bits
  | d::c::x::a =>
    let r := unpack a
    (r.1 ++ [x],r.2 ++ [c,d])
  | _ => ([],[])

theorem recover (x z a : Bits) (h : z.length=2*x.length) :
    unpack (frame x z a) = ((unpack a).1 ++ x,(unpack a).2 ++ z) ∧
    (frame x z a).length = a.length+3*x.length := by
  induction x generalizing z a with
  | nil =>
    have e : z=[] := List.length_eq_zero_iff.mp (by simpa using h)
    subst z
    simp [frame]
  | cons t x ih =>
    rcases z with _|⟨c,_|⟨d,z⟩⟩
    · simp only [List.length_nil,List.length_cons] at h
      omega
    · simp only [List.length_cons,List.length_nil] at h
      omega
    simp only [List.length_cons] at h
    obtain ⟨r,l⟩ := ih z (d::c::t::a) (by omega)
    rw [frame,r,l]
    constructor
    · simp [unpack]
    · simp only [List.length_cons]
      omega

def branch (T : Bool → Tree) : Tree :=
  .fork (.tick (T false)) (.tick (T true))

def row (T : Bool → Bool → Tree) : Tree :=
  .tick (.tick (branch (fun c => branch (T c))))

def feed : Bits → (Bits → Tree) → Tree
  | [],T => .tick (T [])
  | _::x,T => row (fun c d => feed x (fun z => T (c::d::z)))

theorem toss {P : S → Cmd S} {i j : S} {f : Bool → S} {x a b : Bits} {T : Bool → Tree}
    (ask : P i = .toss f) (put : ∀ c, P (f c) = .putA c j)
    (cont : ∀ c, Runs P j x (c::a) b (T c)) :
    Runs P i x a b (branch T) :=
  .toss ask (.putA (put false) (cont false)) (.putA (put true) (cont true))

theorem handoff (q : Q) (K : Q → Cmd (Desk Q)) (x a b : Bits) (T : Bits → Tree)
    (cont : ∀ z : Bits, z.length=2*x.length →
      Runs (code q K) (enter q) [] (frame x z a) b (T z)) :
    Runs (code q K) (rd none) x a b (feed x T) := by
  induction x generalizing a T with
  | nil => exact .read (j := route q) rfl (cont [] rfl)
  | cons t x ih =>
    rw [feed,row]
    refine Runs.read (j := route q) rfl ?_
    refine Runs.putA (bit := t) (q := left none) rfl ?_
    refine toss (f := fun c => left (some c)) (j := right none) rfl (fun _ => rfl) ?_
    intro c
    refine toss (f := fun d => right (some d)) (j := rd none) rfl (fun _ => rfl) ?_
    intro d
    apply ih
    intro z hz
    exact cont (c::d::z) (by simp only [List.length_cons]; omega)

theorem tickLeaves (T : Tree) : (Tree.tick T).leaves = T.leaves := rfl

theorem rowHead (T : Bool → Bool → Tree) (c d : Bool) (z : Bits) :
    (c::d::z ∈ (row T).leaves ↔ z ∈ (T c d).leaves) ∧
    (row T).time (c::d::z) = (T c d).time z + 6 ∧
    (row T).accept (c::d::z) = (T c d).accept z := by
  cases c <;> cases d <;> refine ⟨?_,rfl,rfl⟩ <;>
    simp only [row,branch,tickLeaves,Tree.left_mem,Tree.right_mem]

theorem runPrefix (x z w : Bits) (T : Bits → Tree) (h : z.length=2*x.length) :
    (z++w ∈ (feed x T).leaves ↔ w ∈ (T z).leaves) ∧
    (feed x T).time (z++w) = (T z).time w + (6*x.length+1) ∧
    (feed x T).accept (z++w) = (T z).accept w := by
  induction x generalizing z T with
  | nil =>
    have e : z=[] := List.length_eq_zero_iff.mp (by simpa using h)
    subst z
    exact ⟨Iff.rfl,rfl,rfl⟩
  | cons t x ih =>
    rcases z with _|⟨c,_|⟨d,z⟩⟩
    · simp only [List.length_nil,List.length_cons] at h
      omega
    · simp only [List.length_cons,List.length_nil] at h
      omega
    simp only [List.length_cons] at h
    obtain ⟨l,r,a⟩ := ih z (fun v => T (c::d::v)) (by omega)
    let F := fun c d => feed x (fun v => T (c::d::v))
    obtain ⟨m,s,v⟩ := rowHead F c d (z++w)
    refine ⟨m.trans l,?_,v.trans a⟩
    change (row F).time (c::d::(z++w)) = (T (c::d::z)).time w + (6*(t::x).length+1)
    rw [s]
    change (F c d).time (z++w) = (T (c::d::z)).time w + (6*x.length+1) at r
    rw [r,List.length_cons]
    omega

theorem fixed {x z : Bits} {T : Bits → Tree} (det : ∀ z, (T z).leaves = {[]})
    (h : z ∈ (feed x T).leaves) : z.length=2*x.length := by
  induction x generalizing z T with
  | nil =>
    rw [feed,tickLeaves,det,mem_singleton] at h
    simp [h]
  | cons t x ih =>
    rw [feed] at h
    rcases z with _|⟨c,_|⟨d,z⟩⟩
    · exact (Tree.nil_not_mem _ _ h).elim
    · cases c <;> simp only [row,branch,tickLeaves,Tree.left_mem,Tree.right_mem,
        Tree.nil_not_mem] at h
    have r := ih (T := fun w => T (c::d::w)) (fun _ => det _) ((rowHead _ c d z).1.mp h)
    simp only [List.length_cons]
    omega

/-- Interleaving is low bit first on both coordinates. -/
def zipper : ℕ → ℕ → ℕ → Bits
  | 0,_,_ => []
  | k+1,s,u => s.bodd::u.bodd::zipper k s.div2 u.div2

def parts : Bits → ℕ × ℕ
  | c::d::z =>
    let r := parts z
    (Nat.bit c r.1,Nat.bit d r.2)
  | _ => (0,0)

theorem unzips (k s u : ℕ) (l : s<2^k) (r : u<2^k) :
    parts (zipper k s u) = (s,u) ∧ (zipper k s u).length=2*k := by
  induction k generalizing s u with
  | zero =>
    rw [pow_zero] at l r
    rw [Nat.lt_one_iff.mp l,Nat.lt_one_iff.mp r]
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [pow_succ] at l r
    obtain ⟨e,a⟩ := ih s.div2 u.div2 (by rw [Nat.div2_val]; omega)
      (by rw [Nat.div2_val]; omega)
    rw [zipper,parts,e,List.length_cons,List.length_cons,a]
    exact ⟨Prod.ext (Nat.bit_bodd_div2 s) (Nat.bit_bodd_div2 u),by omega⟩

def tape (n : ℕ) (v : TwoWords n) := zipper n.size v.1.val v.2.val

theorem readback (v : TwoWords n) :
    parts (tape n v) = (v.1.val,v.2.val) ∧ (tape n v).length=2*n.size :=
  unzips _ _ _ v.1.isLt v.2.isLt

theorem distinct (n : ℕ) : Function.Injective (tape n) := by
  intro a b e
  have h := (readback a).1.symm.trans ((congrArg parts e).trans (readback b).1)
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

def test (n : ℕ) (z : Bits) : Bool :=
  if n < 1296 then decide n.Prime else check n ((parts z).1,(parts z).2)

/-- A terminal specification with explicit work before its final halt. -/
def wait : ℕ → Bool → Tree
  | 0,y => .halt y
  | k+1,y => .tick (wait k y)

theorem charged (k : ℕ) (y : Bool) : (wait k y).leaves = {[]} ∧
    (wait k y).time [] = k+1 ∧ (wait k y).accept [] = y := by
  induction k with
  | zero => simp [wait,Tree.leaves,Tree.time,Tree.accept]
  | succ k ih =>
    rw [wait]
    exact ⟨ih.1,congrArg Nat.succ ih.2.1,ih.2.2⟩

def pending (n : ℕ) (work : Bits → ℕ) (z : Bits) := wait (work z) (test n z)
def trace (n : ℕ) (work : Bits → ℕ) := feed n.bits (pending n work)

theorem installed (q : Q) (K : Q → Cmd (Desk Q)) (n : ℕ) (work : Bits → ℕ)
    (service : ∀ z : Bits, z.length=2*n.size →
      Runs (code q K) (enter q) [] (frame n.bits z []) [] (pending n work z)) :
    Runs (code q K) (rd none) n.bits [] [] (trace n work) := by
  apply handoff
  intro z h
  rw [Nat.size_eq_bits_len] at h
  exact service z h

theorem width (work : Bits → ℕ) {z : Bits} (h : z ∈ (trace n work).leaves) :
    z.length=2*n.size := by
  rw [← Nat.size_eq_bits_len]
  exact fixed (T := pending n work) (fun _ => (charged _ _).1) h

theorem exactLeaf (work : Bits → ℕ) {z : Bits} (h : z.length=2*n.size) :
    z ∈ (trace n work).leaves ∧ (trace n work).accept z = test n z ∧
    (trace n work).time z = (work z+1)+(6*n.size+1) := by
  have w : z.length=2*n.bits.length := by rw [Nat.size_eq_bits_len,h]
  obtain ⟨l,t,a⟩ := runPrefix n.bits z [] (pending n work) w
  rw [List.append_nil] at l t a
  rw [Nat.size_eq_bits_len] at t
  obtain ⟨u,v,j⟩ := charged (work z) (test n z)
  refine ⟨l.mpr ?_,a.trans j,t.trans (congrArg (·+(6*n.size+1)) v)⟩
  rw [pending,u]
  exact mem_singleton_self _

theorem fair (n : ℕ) (work : Bits → ℕ) :
    (trace n work).leaves.sum weight = 1 ∧
    (∀ z : Bits, z ∈ (trace n work).leaves ↔ z.length=2*n.size) ∧
    (∀ u ∈ (trace n work).leaves, ∀ v ∈ (trace n work).leaves, u <+: v → u=v) :=
  ⟨(trace n work).mass_one,fun _ => ⟨width work,fun h => (exactLeaf work h).1⟩,
    fun _ a _ b => (trace n work).prefix_free a b⟩

theorem genSteps (work : Bits → ℕ) {z : Bits} (h : z ∈ (trace n work).leaves) :
    (trace n work).time z + z.length = (work z+1)+(8*n.size+1) := by
  have w := width work h
  rw [(exactLeaf work w).2.2,w]
  omega

theorem verSteps (work : Bits → ℕ) (c : Bits) {limit : ℕ}
    (cap : ∀ z : Bits, z.length=2*n.size → work z ≤ limit) :
    (trace n work).time c + 1 ≤ limit + 6*n.size + 3 := by
  obtain ⟨z,hz,h⟩ := (trace n work).dominated c
  have w := width work hz
  rw [(exactLeaf work w).2.2] at h
  have := cap z w
  omega

theorem safe (work : Bits → ℕ) (z : Bits) (h : (trace n work).accept z=true) :
    n.Prime ∧ 0 < z.length ∧ z.length ≤ budget n.size := by
  have e := width work (Tree.accepted_leaf h)
  have ok := (exactLeaf work e).2.1.symm.trans h
  have pr : n.Prime := by
    rw [test] at ok
    split at ok
    · exact of_decide_eq_true ok
    · exact secure ok
  have big := Nat.size_pos.mpr pr.pos
  refine ⟨pr,by omega,?_⟩
  unfold budget
  rw [e]
  nlinarith

theorem winningWords (hp : p.Prime) :
    ∃ W : Finset (TwoWords p), 2^(2*p.size)<32*W.card ∧
      ∀ v ∈ W, test p (tape p v)=true := by
  have card : Fintype.card (TwoWords p) = 2^(2*p.size) := by
    rw [Fintype.card_prod,Fintype.card_fin,two_mul,pow_add]
  by_cases small : p < 1296
  · refine ⟨univ,?_,fun _ _ => by rw [test,ite_eq_left small,decide_eq_true_eq]; exact hp⟩
    rw [card_univ,card]
    have := Nat.two_pow_pos (2*p.size)
    omega
  obtain ⟨W,h,a⟩ := pairMass hp (hp.odd_of_ne_two (by omega)) (by omega)
  rw [card] at h
  refine ⟨W,h,?_⟩
  intro v hv
  rw [test,ite_eq_right small,(readback v).1]
  exact a v hv

def winners (n : ℕ) (work : Bits → ℕ) :=
  (trace n work).leaves.filter fun z => (trace n work).accept z=true

theorem retainedMass (hp : p.Prime) (work : Bits → ℕ) :
    1 < 32*((winners p work).sum weight) := by
  obtain ⟨W,count,all⟩ := winningWords hp
  have incl : W.image (tape p) ⊆ winners p work := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨m,e,_⟩ := exactLeaf work (readback v).2
    exact mem_filter.mpr ⟨m,e.trans (all v hv)⟩
  have low : 1 < 32*((W.image (tape p)).sum weight) := by
    rw [sum_image (distinct p).injOn]
    simp only [weight,show ∀ v : TwoWords p, (tape p v).length=2*p.size from fun v =>
      (readback v).2,sum_const,nsmul_eq_mul]
    rw [← mul_assoc,← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity),one_mul]
    exact_mod_cast count
  exact low.trans_le (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg incl (by intros; unfold weight; positivity)) (by norm_num))

theorem loadShare (hp : p.Prime) (work : Bits → ℕ) :
    (∑ z ∈ (trace p work).leaves, weight z * ((8*p.size+1 : ℕ) : ℚ)) /
      ((winners p work).sum weight) < 32*((8*p.size+1 : ℕ) : ℚ) := by
  have h := retainedMass hp work
  have hw : 0 < (winners p work).sum weight := by linarith
  rw [← sum_mul,Tree.mass_one,one_mul,div_lt_iff₀ hw]
  have pos : 0 < ((8*p.size+1 : ℕ) : ℚ) := by positivity
  have bound := mul_lt_mul_of_pos_left h pos
  rw [mul_one] at bound
  exact bound.trans_eq (by ring)

theorem complete (hp : p.Prime) (work : Bits → ℕ) :
    ∃ z : Bits, (trace p work).accept z = true := by
  obtain ⟨W,h,all⟩ := winningWords hp
  have pos := Nat.two_pow_pos (2*p.size)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < W.card by omega)
  exact ⟨tape p v, (exactLeaf work (readback v).2).2.1.trans (all v hv)⟩

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Intake
