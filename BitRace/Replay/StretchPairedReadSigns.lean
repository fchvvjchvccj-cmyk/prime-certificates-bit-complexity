import BitRace.Replay.StretchRestore
import Mathlib.Data.ZMod.Basic

/-!
One true pass on the EF18 Montgomery frame via Trim.run from the
private EF18 baseline R0006. Every row is marked live; the extra
mark costs two ticks per row compared to a plain sliding pass. The first two canonical
registers x,y are compared against z and against its negative, without a
test of an unbounded value in the control table. The two carries are
independent and finite. All rows, suffixes, and the external input survive.
This implements comparisons only, not the production of x,y,z.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.ReadSigns

open Replay

variable {K J n : ℕ}

abbrev Tag := Bool × Option Bool
abbrev State := Tag × Tag
abbrev Result := (Bool × Bool) × (Bool × Bool)
abbrev PC (K : ℕ) := Trim.PC State (5*K+1) (5*K+1)
abbrev Lane (K : ℕ) := Block K × Block K × Block K × Block K
abbrev View (K : ℕ) := Column (5*K+1) → Lane K

inductive Panel (e : View K) : List (Column (5*K+1)) → ℕ → ℕ → ℕ → ℕ → Prop where
  | nil : Panel e [] 0 0 0 0
  | cons {c : Column (5*K+1)} {cs : List (Column (5*K+1))} {x y z n : ℕ}
      (visible : e c=(low K x,low K y,low K z,low K n))
      (rest : Panel e cs (x/2^K) (y/2^K) (z/2^K) (n/2^K)) :
      Panel e (c::cs) x y z n

def cost (K J : ℕ) := (20*K+10)*J+4

def fresh : State := ((true,some false),(true,some false))

def equal (b : Bool) (x z : ℕ) := decide (b=true ∧ x=z)

def opposite (x z n : ℕ) : Option Bool → Bool
  | none => false
  | some c => decide (x+z+c.toNat=n)

def carry (K x z n : ℕ) : Option Bool → Option Bool
  | none => none
  | some c =>
    let v := x+z+c.toNat
    if v%(2^K)=n then some (decide (2^K≤v)) else none

def digit (K : ℕ) (q : Tag) (x z n : ℕ) : Tag :=
  (equal q.1 x z,carry K x z n q.2)

def result (q : Tag) (x z n : ℕ) := (equal q.1 x z,opposite x z n q.2)

def report (q : State) (x y z n : ℕ) : Result := (result q.1 x z n,result q.2 y z n)

def advance (q : State) (v : Lane K) : State :=
  let (x,y,z,w) := v
  (digit K q.1 x.val z.val w.val,digit K q.2 y.val z.val w.val)

def rule (e : View K) : Trim.Rule State (5*K+1) (5*K+1) :=
  fun q c => (advance q (e c),true,c)

def vote (head : Bool) (r : Result) :=
  if head then !(r.1.1 && r.2.1) else (r.1.1 || r.1.2) && (r.2.1 || r.2.2)

def answer (head : Bool) (x y z : ZMod n) :=
  if head then decide (x≠z ∨ y≠z) else decide ((x=z ∨ x= -z) ∧ (y=z ∨ y= -z))

theorem align {b j u v : ℕ} (pos : 0<b) (small : u<b) :
    u+b*v=j ↔ u=j%b ∧ v=j/b := by
  constructor
  · intro h
    obtain ⟨a,c⟩ := (Nat.div_mod_unique pos).mpr ⟨h,small⟩
    exact ⟨c.symm,a.symm⟩
  rintro ⟨rfl,rfl⟩
  exact Nat.mod_add_div _ _

theorem nextEq (x z b : ℕ) (q : Bool) :
    equal (equal q (x%b) (z%b)) (x/b) (z/b)=equal q x z := by
  rw [Bool.eq_iff_iff]
  simp only [equal,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,h⟩,r⟩
    refine ⟨a,?_⟩
    have j := Nat.mod_add_div x b
    rw [h,r,Nat.mod_add_div] at j
    exact j.symm
  rintro ⟨a,rfl⟩
  exact ⟨⟨a,rfl⟩,rfl⟩

theorem add (x z b : ℕ) (pos : 0<b) (c : Bool) :
    let v := x%b+z%b+c.toNat
    x+z+c.toNat=v%b+b*(x/b+z/b+(decide (b≤v)).toNat) := by
  let v := x%b+z%b+c.toNat
  have small : v<2*b := by
    have := Nat.mod_lt x pos
    have := Nat.mod_lt z pos
    have : c.toNat≤1 := by cases c <;> decide
    unfold v
    omega
  have bit : v%b+b*(decide (b≤v)).toNat=v := by
    by_cases hi : b≤v
    · rw [decide_eq_true hi,Bool.toNat_true,mul_one,Nat.mod_eq_sub_mod hi,
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [decide_eq_false hi,Bool.toNat_false,mul_zero,add_zero,Nat.mod_eq_of_lt (by omega)]
  have ax := Nat.mod_add_div x b
  have az := Nat.mod_add_div z b
  dsimp only
  rw [Nat.mul_add,Nat.mul_add]
  unfold v at bit
  omega

theorem nextOpp (K x z n : ℕ) (q : Option Bool) :
    opposite (x/2^K) (z/2^K) (n/2^K) (carry K (x%2^K) (z%2^K) (n%2^K) q) =
      opposite x z n q := by
  cases q with
  | none => rfl
  | some c =>
    rw [Bool.eq_iff_iff,show opposite x z n (some c)=decide (x+z+c.toNat=n) from rfl,
      decide_eq_true_eq,add x z (2^K) (by positivity) c,
      align (Nat.two_pow_pos K) (Nat.mod_lt _ (Nat.two_pow_pos K)),carry]
    split
    · rename_i h
      rw [opposite,decide_eq_true_eq,and_iff_right h]
    · rename_i h
      constructor
      · intro bad
        cases bad
      intro r
      exact (h r.1).elim

theorem recover (K : ℕ) (q : Tag) (x z n : ℕ) :
    result (digit K q (x%2^K) (z%2^K) (n%2^K)) (x/2^K) (z/2^K) (n/2^K) =
      result q x z n :=
  Prod.ext (nextEq x z (2^K) q.1) (nextOpp K x z n q.2)

theorem scan (e : View K) {cs : List (Column (5*K+1))} {x y z n : ℕ}
    (ok : Panel e cs x y z n) (q : State) :
    let v := Trim.trans (rule e) q cs
    v.2=cs.map (fun c => (true,c)) ∧ report v.1 0 0 0 0=report q x y z n := by
  induction ok generalizing q with
  | nil => exact ⟨rfl,rfl⟩
  | @cons c cs x y z n visible _ ih =>
    obtain ⟨shape,r⟩ := ih (advance q (e c))
    dsimp only
    rw [Trim.trans,List.map_cons]
    refine ⟨congrArg (List.cons _) shape,r.trans ?_⟩
    rw [visible]
    exact Prod.ext (recover K q.1 x z n) (recover K q.2 y z n)

theorem keep {m : ℕ} (cs : List (Column m)) (nonempty : cs≠[]) :
    Trim.Cut (cs.map fun c => (true,c)) cs := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    by_cases h : cs=[]
    · subst cs
      exact ⟨[],c,[],rfl,rfl,by simp⟩
    exact (ih h).prepend (true,c)

variable [NeZero n]

theorem either (x z : ZMod n) :
    x.val=z.val ∨ x.val+z.val=n ↔ x=z ∨ x= -z := by
  have ex := ZMod.val_lt x
  have ez := ZMod.val_lt z
  by_cases h : z=0
  · rw [h,neg_zero,ZMod.val_zero,add_zero,or_self]
    exact Iff.trans (or_iff_left (by omega : x.val ≠ n)) (ZMod.val_eq_zero _)
  let : NeZero z := ⟨h⟩
  have t : x.val=z.val ↔ x=z := (ZMod.val_injective n).eq_iff
  have u : x.val=(-z).val ↔ x= -z := (ZMod.val_injective n).eq_iff
  rw [← t,← u,ZMod.val_neg_of_ne_zero]
  omega

theorem choose (head : Bool) (x y z : ZMod n) :
    vote head (report fresh x.val y.val z.val n)=answer head x y z := by
  rw [Bool.eq_iff_iff]
  cases head with
  | false =>
    change (((decide (true=true ∧ x.val=z.val) || decide (x.val+z.val+0=n)) &&
      (decide (true=true ∧ y.val=z.val) || decide (y.val+z.val+0=n))) = true ↔
      decide ((x=z ∨ x= -z) ∧ (y=z ∨ y= -z))=true)
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,true_and,Nat.add_zero,either]
  | true =>
    change ((!(decide (true=true ∧ x.val=z.val) && decide (true=true ∧ y.val=z.val))) = true ↔
      decide (x≠z ∨ y≠z)=true)
    rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Bool.and_eq_true]
    simp only [decide_eq_true_eq,true_and,(ZMod.val_injective n).eq_iff]
    constructor
    · intro h
      by_cases e : x=z
      · exact Or.inr (fun hy => h ⟨e,hy⟩)
      exact Or.inl e
    rintro (hx|hy) ⟨a,b⟩
    · exact hx a
    · exact hy b

variable {S : Type} {C : S → Cmd S} {f : PC K → S} {go : Bool → S}
  {w a b : Bits} {tree : Tree} {e : View K}

def target (head : Bool) (go : Bool → S) (q : State) :=
  go (vote head (report q 0 0 0 0))

theorem run (head : Bool) (h : Trim.Linked C (rule e) f (target head go))
    {cs : List (Column (5*K+1))} (nonempty : cs≠[]) (x y z : ZMod n)
    (ok : Panel e cs x.val y.val z.val n)
    (out : Runs C (go (answer head x y z)) w (stack cs a) b tree) :
    Runs C (f (.entry fresh)) w (stack cs a) b
      (timed (cost K cs.length) tree) := by
  have r := scan e ok fresh
  let q := (Trim.trans (rule e) fresh cs).1
  have cut : Trim.Cut (Trim.trans (rule e) fresh cs).2 cs := by
    rw [r.1]
    exact keep cs nonempty
  have done : target head go q=go (answer head x y z) := by
    exact congrArg go ((congrArg (vote head) r.2).trans (choose head x y z))
  have t : Runs C (target head go q) w (stack cs a) b tree := by rw [done];exact out
  have bill : cost K cs.length=Trim.price (5*K+1) (5*K+1) cs.length cs.length := by
    unfold cost Trim.price
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.mul_one]
    omega
  rw [bill]
  exact Trim.run h cut t

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.ReadSigns
