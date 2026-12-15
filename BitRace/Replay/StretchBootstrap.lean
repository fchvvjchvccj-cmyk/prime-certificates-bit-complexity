import BitRace.Replay.StretchRadix

/-! Lift both the initialized base and the unit into the same domain.
The number of rounds is the tape length; no digit count is in control. -/
namespace BitRace.PowerClass.Stretch.Sparse.Dual
open Replay Wheel

abbrev Address (K : ℕ) := Slide.PC (State K) (5*K+1)
variable {S : Type} {K J n x y : ℕ} {e : Wire K}
  {C : S → Cmd S} {entry : Mode K → Address K → S} {exit : S}
  {w p b : Bits} {tree : Tree}

def route (f : Mode K → Address K → S) (go : S) : Mode K → State K → S
  | none, v => f (pick v) (.start (init K))
  | some (_,_,last), _ => if last then go else f none (.start (init K))

def Linked (L : S → Cmd S) (E : Wire K) (f : Mode K → Address K → S) (go : S) :=
  ∀ mode, Slide.Linked L (job E mode) (f mode) (route f go mode)

def grow (K n x i : ℕ) := ((2^K)^i*x)%n

theorem inc (K n x i : ℕ) : 2^K * grow K n x i % n = grow K n x (i+1) := by
  unfold grow
  rw [Nat.mul_mod_mod,pow_succ',mul_assoc]

def slate (e : Wire K) (J x y n i : ℕ) :=
  pack e J (grow K n x i) (grow K n y i) n (if i=J then 1 else 2^i)

theorem marker {i : ℕ} {done : Bool} (hi : i<J)
    (h : done.toNat=2 * 2^i/2^J) : done=true ↔ i+1=J := by
  rw [← Bool.toNat_eq_one,h,← pow_succ']
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with last|more
  · rw [show i+1=J from last,Nat.div_self (by positivity)]
    simp
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) more)]
    simp [more.ne]

theorem loop (h : Linked C e entry exit) (pos : 0<n) (fit : n<(2^K)^J)
    {i j : ℕ} (live : 0<j) (time : i+j=J)
    (out : Runs C exit w (stack (slate e J x y n J) p) b tree) :
    Runs C (entry none (.start (init K))) w (stack (slate e J x y n i) p) b
      (timed (j*(2*Mont.cycle K J)) tree) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    let src := slate e J x y n i
    let dst := slate e J x y n (i+1)
    let v := Slide.flow (job e none) (init K) src
    let u := Slide.flow (job e (pick v.1)) (init K) src
    have lt : i<J := by omega
    have run := passes (x:=grow K n x i) (y:=grow K n y i) e pos fit
      (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) (Nat.pow_lt_pow_right (by decide) lt)
    have old : src=pack e J (grow K n x i) (grow K n y i) n (2^i) := by
      unfold src slate
      rw [ite_eq_right lt.ne]
    rw [← old] at run
    have last : v.1.mark=true ↔ i+1=J := marker lt run.2.1
    have second : u.2=dst := by
      refine run.2.2.trans ?_
      change output e J (grow K n x i) (grow K n y i) n (2^i) v.1.mark=_
      unfold output dst slate
      rw [inc,inc,← pow_succ']
      simp only [last]
    have tail : Runs C (route entry exit (pick v.1) u.1) w (stack dst p) b
        (timed (j*(2*Mont.cycle K J)) tree) := by
      rw [pick,route]
      by_cases finished : j=0
      · rw [ite_eq_left (last.mpr (by omega)),finished,Nat.zero_mul]
        unfold dst
        rw [show i+1=J by omega]
        exact out
      · rw [ite_eq_right (mt last.mp (by omega))]
        exact ih (by omega) (by omega)
    have width : src.length=J := len e _ _ _ _ _ _ _
    have pass2 := Slide.stage (q:=init K) (next:=u.1) (h (pick v.1)) src dst
      (Prod.ext rfl second) ((show dst.length=J from len e _ _ _ _ _ _ _).trans width.symm) tail
    have pass1 := Slide.stage (q:=init K) (next:=v.1) (h none) src src
      (Prod.ext rfl run.1) rfl pass2
    rw [width,← timed_add,← timed_add,← two_mul,add_comm (2*Mont.cycle K J),
      ← Nat.succ_mul] at pass1
    exact pass1

abbrev PC (K : ℕ) := Mode K × Address K
def main (K : ℕ) : PC K := (none,.start (init K))
def code (e : Wire K) (f : PC K → S) (go : S) : PC K → Cmd S
  | (m,s) => Slide.code (job e m) (fun c => f (m,c))
      (route (fun u c => f (u,c)) go m) s

theorem scaled (h : Linked C e entry exit) (pos : 1<n) (fit : n<(2^K)^J)
    (size : 0<J) (sx : x<n)
    (out : Runs C exit w (stack (pack e J (grow K n x J) (grow K n 1 J) n 1) p) b tree) :
    Runs C (entry none (.start (init K))) w (stack (pack e J x 1 n 1) p) b
      (timed (J*(2*Mont.cycle K J)) tree) := by
  have tail : Runs C exit w (stack (slate e J x 1 n J) p) b tree := by
    rw [slate,ite_eq_left rfl]
    exact out
  have start := loop h (by omega) fit size (Nat.zero_add _) tail
  rw [slate,ite_eq_right size.ne,grow,grow,pow_zero,one_mul,one_mul,Nat.mod_eq_of_lt sx,
    Nat.mod_eq_of_lt pos,pow_zero] at start
  exact start

theorem cast [NeZero n] (K J : ℕ) (x : ZMod n) :
    grow K n x.val J = ((((2^K)^J : ℕ) : ZMod n)*x).val := by
  have h := ZMod.natCast_zmod_val x
  calc
    _ = ((((2^K)^J * x.val : ℕ) : ZMod n)).val := (ZMod.val_natCast _ _).symm
    _ = _ := by rw [Nat.cast_mul,h]

end BitRace.PowerClass.Stretch.Sparse.Dual

/-! A guarded scalar lane starts on the old raw clock frame. The low
sample is saved in finite control before it is overwritten. On return,
accept and reject both receive the byte-exact original frame. -/
namespace BitRace.PowerClass.Stretch.Sparse.Book
open Wheel Slide
variable {I : Type} {K J n x m : ℕ} {A : Adapter I K (5*K+1) m}

def entryRule (A : Adapter I K (5*K+1) m) (e : Wire K) : Rule (Bool × Block K) (5*K+1) where
  step q c :=
    let d := A.pro.read c
    ((false,if q.1 then d.2 else q.2),
      some (e (d.2,low K q.1.toNat,d.2,d.1,0,q.1)))
  final _ := none

theorem seed (e : Wire K) (hk : 0<K) (src : Source A.pro J n x (Trim.frame A.raw J n x))
    (f : Bool) (saved : Block K) :
    flow (entryRule A e) (f,saved) (Trim.frame A.raw J n x) =
      ((if J=0 then f else false,if f ∧ 0<J then low K x else saved),
        Dual.pack e J x f.toNat n f.toNat) := by
  induction J generalizing n x f saved with
  | zero => simp [Trim.frame,flow,Dual.pack,rows,entryRule]
  | succ J ih =>
    rw [Trim.frame] at src ⊢
    cases src with
    | cons first tail =>
      have step :
          (entryRule A e).step (f,saved) (A.raw.write (low K n) (low K x)) =
            ((false,if f then low K x else saved),
              some (e (col K x f.toNat x n 0 f.toNat))) := by
        simp only [entryRule,first,col]
        cases f <;> rfl
      rw [flow,step]
      have rem := ih tail false (if f then low K x else saved)
      rw [show flow _ (false,_) _=_ from rem]
      have h : f.toNat/2^K=0 := Nat.div_eq_of_lt (by
        cases f with
        | false => exact Nat.two_pow_pos _
        | true => exact one_lt_pow₀ (by decide) (by omega))
      cases f with
      | false => simp [Dual.pack,rows]
      | true => simp only [Bool.toNat_true] at h; simp [Dual.pack,rows,h]

def finish (A : Adapter I K (5*K+1) m) (e : Wire K) : Rule (Block K × Bool) (5*K+1) where
  step q c :=
    let d := e.symm c
    ((0,q.2 && decide (d.2.1.val=0)),some (A.raw.write d.2.2.2.1 q.1))
  final _ := none

theorem undo (A : Adapter I K (5*K+1) m) (e : Wire K)
    (saved : x<2^K) {y : ℕ} (fit : y<(2^K)^J) (u v t mask : ℕ) (p : Bool) :
    let r := flow (finish A e) (low K x,p) (rows e J u y v n t mask)
    r.2=Trim.frame A.raw J n x ∧ r.1.2=(p && decide (y=0)) := by
  induction J generalizing n x y u v t mask p with
  | zero =>
    rw [pow_zero] at fit
    simp [Trim.frame,rows,flow,finish,show y=0 by omega]
  | succ J ih =>
    let q := p && decide (y%2^K=0)
    have h : (finish A e).step (low K x,p) (e (col K u y v n t mask)) =
        ((low K 0,q),some (A.raw.write (low K n) (low K x))) := by
      simp only [finish,Equiv.symm_apply_apply,col]
      rfl
    obtain ⟨tail,ans⟩ := ih (n:=n/2^K) (x:=0) (by positivity)
      (divide_tail (by positivity) fit) (u/2^K) (v/2^K) (t/2^K) (mask/2) q
    dsimp only
    rw [rows,flow,h,Trim.frame,Nat.div_eq_of_lt saved]
    refine ⟨congrArg (List.cons _) tail,ans.trans ?_⟩
    have eq : y%2^K=0 ∧ y/2^K=0 ↔ y=0 := by
      constructor
      · rintro ⟨a,b⟩
        simpa [a,b] using (Nat.mod_add_div y (2^K)).symm
      · rintro rfl
        simp
    apply Bool.eq_iff_iff.mpr
    simp only [q,Bool.and_eq_true,decide_eq_true_eq,and_assoc,eq]

end BitRace.PowerClass.Stretch.Sparse.Book

/-! Transfer a key over an untouched frame. The existing dispatch
loop pops the first delimiter and optionally one digit; restore exactly
those bits before starting the independent initialization phase. -/
namespace BitRace.PowerClass.Stretch.Sparse.Ship
open Replay
variable {S : Type} {C : S → Cmd S} {w a b : Bits} {tree : Tree}

inductive PC where
  | head (c : Drive.PC)
  | again (q : Bool)
  | tag (q : Bool)
  deriving Fintype

def code (f : PC → S) (go : S) : PC → Cmd S
  | .head c => Drive.instr (f ∘ PC.head) (f ∘ PC.again) (f (.tag false)) c
  | .again q => .putB q (f (.tag true))
  | .tag q => .putB q go

def tax : Bits → ℕ
  | [] => 2
  | _::_ => 4

theorem put_back {f : PC → S} {go : S} (h : ∀ t, C (f t)=code f go t) (xs : Bits)
    (r : Runs C go w a (Drive.put xs b) tree) :
    Runs C (f (.head .call)) w a (Drive.put xs b) (timed (tax xs) tree) := by
  cases xs with
  | nil =>
    refine .getB (by rw [h,code,Drive.instr]) ?_
    change Runs C (f (.tag false)) w a b _
    exact .putB (by rw [h,code]) r
  | cons x xs =>
    refine .getB (by rw [h,code,Drive.instr]) ?_
    change Runs C (f (.head .select)) w a (x::Drive.put xs b) _
    refine .getB (by rw [h,code,Drive.instr]) ?_
    change Runs C (f (.again x)) w a (Drive.put xs b) _
    exact .putB (by rw [h,code]) (.putB (by rw [h,code]) r)

theorem dispatch {f : PC → S} {go : S} (h : ∀ t, C (f t)=code f go t) (key : Bits)
    (r : Runs C go w a (Drive.put key.reverse b) tree) :
    Runs C (f (.head .start)) w (Drive.put key a) b
      (timed (4*key.length+2+tax key.reverse) tree) := by
  rw [timed_add]
  exact Drive.transfer (entry:=f ∘ PC.head) (work:=f ∘ PC.again) (stop:=f (.tag false))
    (fun t => h (.head t)) key (put_back h _ r)

end BitRace.PowerClass.Stretch.Sparse.Ship
