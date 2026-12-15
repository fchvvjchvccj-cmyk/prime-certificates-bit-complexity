import BitRace.Replay.StretchNormalize

namespace BitRace.PowerClass.Stretch.Sparse.Offset
open Wheel Replay

variable {K J x y z n t m : ℕ} {op : Op} {e : Wire K}

def result (e : Wire K) (J x y z n t : ℕ) (op : Op) :=
  let r := term op x y t%n
  rows e J (bindX op x r) (bindY op y r) z n 0 1

theorem mod_rows (e : Wire K) (J x y z n s q : ℕ) (op : Op) :
    rows e J (bindX op x (q*(2^K)^J+s)) (bindY op y (q*(2^K)^J+s)) z n 0 1 =
      rows e J (bindX op x s) (bindY op y s) z n 0 1 := by
  rw [Nat.add_comm _ s]
  cases op with
  | product => simpa only [bindX,bindY,zero_mul,add_zero] using same e J s y z n 0 1 q 0
  | fused => simpa only [bindX,bindY,zero_mul,add_zero] using same e J x s z n 0 1 0 q
  | mix => simpa only [bindX,bindY,zero_mul,add_zero] using same e J x s z n 0 1 0 q

theorem passes (e : Wire K) (J x y z n t m : ℕ) (op : Op)
    (pos : 0<n) (room : 3*n ≤ (2^K)^J) (fit : term op x y t < 3*n)
    (sx : x < (2^K)^J) (sy : y < (2^K)^J) (st : t < (2^K)^J) :
    let f := rows e J x y z n t m
    let v := Slide.flow (task e op none) origin f
    let i := pick v.1.1
    v.2=f ∧ (Slide.flow (task e op (some i)) origin f).2=result e J x y z n t op := by
  let f := rows e J x y z n t m
  let v := Slide.flow (task e op none) origin f
  let i := pick v.1.1
  have ok : n<(2^K)^J := by omega
  have totalV (j : Fin 3) : values op J K x y n t origin j =
      term op x y t + j.val*((2^K)^J-n) := seed op j x y t ok
  obtain ⟨raw,g⟩ := law e op none origin ok sx sy st z m
  have sel := select v.1.1 pos room fit (fun j => by rw [← totalV];exact g j)
  have re := (law e op (some i) origin ok sx sy st z m).1
  rw [deliver] at re
  rw [totalV,show term op x y t + i.val*((2^K)^J-n)=_ from sel] at re
  exact ⟨raw,re.trans (mod_rows e J x y z n _ i.val op)⟩

abbrev Address (K : ℕ) := Slide.PC State (5*K+1)
variable {S : Type} {C : S → Cmd S} {entry : Mode → Address K → S} {exit : S}
    {w a b : Bits} {tree : Tree}

def route (f : Mode → Address K → S) (go : S) : Mode → State → S
  | none, v => f (some (pick v.1)) (.start origin)
  | some _, _ => go

def Linked (C : S → Cmd S) (e : Wire K) (op : Op)
    (f : Mode → Address K → S) (go : S) :=
  ∀ mode, Slide.Linked C (task e op mode) (f mode) (route f go mode)

theorem run (h : Linked C e op entry exit)
    (pos : 0<n) (room : 3*n ≤ (2^K)^J) (fit : term op x y t < 3*n)
    (sx : x < (2^K)^J) (sy : y < (2^K)^J) (st : t < (2^K)^J) (m : ℕ)
    (out : Runs C exit w (stack (result e J x y z n t op) a) b tree) :
    Runs C (entry none (.start origin)) w (stack (rows e J x y z n t m) a) b
      (timed (2*Mont.cycle K J) tree) := by
  let f := rows e J x y z n t m
  let v := Slide.flow (task e op none) origin f
  let i := pick v.1.1
  let w' := Slide.flow (task e op (some i)) origin f
  have r := passes e J x y z n t m op pos room fit sx sy st
  have size : f.length=J := len e _ _ _ _ _ _ _
  have dest : (result e J x y z n t op).length=f.length := by
    rw [result,size]
    exact len e _ _ _ _ _ _ _
  have second := Slide.stage (q:=origin) (next:=w'.1) (h (some i)) f
    (result e J x y z n t op) (Prod.ext rfl r.2) dest out
  have first := Slide.stage (q:=origin) (next:=v.1) (h none) f f (Prod.ext rfl r.1) rfl second
  rw [size,← timed_add,← two_mul] at first
  exact first

end BitRace.PowerClass.Stretch.Sparse.Offset

/-! A finite subroutine for a scaled product or square followed by
one canonicalization. The two untouched operands can include the
fixed base. The answer is written in canonical form even on odd
composite moduli. No inverse of a data operand is required. -/
namespace BitRace.PowerClass.Stretch.Sparse.Pulse
open Wheel Replay

abbrev CleanPC (K : ℕ) := Offset.Mode × Offset.Address K
abbrev MulPC (K : ℕ) := Wheel.Address K ⊕ CleanPC K

variable {K J n : ℕ} {e : Wire K} {sq fused : Bool}
    {S : Type} {C : S → Cmd S} {f : CleanPC K → S} {ι : MulPC K → S}
    {exit : S} {w p b : Bits} {tree : Tree}

def beginClean (K : ℕ) : CleanPC K := (none,.start Offset.origin)
def beginMul (K : ℕ) : MulPC K := .inl (.start (start 0))

def clean (e : Wire K) (op : Offset.Op) (f : CleanPC K → S) (go : S) :
    CleanPC K → Cmd S
  | (m,j) => Slide.code (Offset.task e op m) (fun r => f (m,r))
      (Offset.route (fun d r => f (d,r)) go m) j

def operation (fused : Bool) : Offset.Op := if fused then .fused else .product

def mul (e : Wire K) (sq fused : Bool) (ι : MulPC K → S) (go : S) : MulPC K → Cmd S
  | .inl pc => Slide.code (rule sq e) (ι ∘ Sum.inl)
      (link (ι ∘ Sum.inl) (ι (.inr (beginClean K)))) pc
  | .inr pc => clean e (operation fused) (ι ∘ Sum.inr) go pc

def Connected (C : S → Cmd S) (e : Wire K) (sq fused : Bool)
    (ι : MulPC K → S) (exit : S) :=
  ∀ t, C (ι t) = mul e sq fused ι exit t

def inverse (K J n : ℕ) := (((2^K)^J : ℕ) : ZMod n)⁻¹

def row (e : Wire K) (J : ℕ) (x y z : ZMod n) :=
  rows e J x.val y.val z.val n 0 1

def ticks (K J : ℕ) := (J+2)*Mont.cycle K J

theorem basic (h : Connected C e sq fused ι exit) (pos : 0<n) (room : 3*n ≤ (2^K)^J)
    (size : 0<J) (x y z : ℕ) (sx : x<n) (sy : y<n)
    (u : ℕ) (target : u = if sq then x else y)
    (out : Runs C exit w (stack (Offset.result e J x y z n
      (trail K n x u J) (operation fused)) p) b tree) :
    Runs C (ι (beginMul K)) w (stack (rows e J x y z n 0 1) p) b (timed (ticks K J) tree) := by
  have hu : u<n := by rw [target];split <;> assumption
  have bound := bounded K x u J pos
  have fit : Offset.term (operation fused) x y (trail K n x u J) < 3*n := by
    cases fused <;> simp only [operation,Bool.false_eq_true,ite_false,ite_true,Offset.term] <;> omega
  have linked : Offset.Linked C e (operation fused) (fun m t => ι (.inr (m,t))) exit :=
    fun m t => h (.inr (m,t))
  have tail := Offset.run linked pos room fit (by omega) (by omega) (by omega) 0 out
  have stage : Slide.Linked C (rule sq e) (ι ∘ Sum.inl)
      (link (ι ∘ Sum.inl) (ι (.inr (beginClean K)))) := fun s => h (.inl s)
  have first := kernel stage target pos (by omega) hu size tail
  rw [← timed_add,← Nat.add_mul] at first
  exact first

variable [NeZero n]

omit [NeZero n] in
theorem lifted (a : ZMod n) {h : ℕ} (eq : (h : ZMod n) = a) : h%n=a.val := by
  have r := congrArg ZMod.val eq
  simpa only [ZMod.val_natCast] using r

theorem stored (odd : Odd n) (room : 3*n ≤ (2^K)^J) (x y : ZMod n) :
    (trail K n x.val y.val J : ZMod n)=Mont.times (inverse K J n) x y := by
  have ok := ZMod.val_lt x
  have fit : x.val < (2^K)^J := by omega
  rw [product odd fit,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rfl

theorem scaled (h : Connected C e sq false ι exit)
    (odd : Odd n) (room : 3*n ≤ (2^K)^J) (size : 0<J)
    (x y z : ZMod n)
    (out : Runs C exit w (stack (row e J
      (Mont.times (inverse K J n) x (if sq then x else y)) y z) p) b tree) :
    Runs C (ι (beginMul K)) w (stack (row e J x y z) p) b (timed (ticks K J) tree) := by
  let u := if sq then x else y
  have eq : u.val = if sq then x.val else y.val := by cases sq <;> rfl
  apply basic h odd.pos room size x.val y.val z.val (ZMod.val_lt _) (ZMod.val_lt _) u.val eq
  have value := lifted _ (stored odd room x u)
  change Runs C exit w (stack (rows e J
    (trail K n x.val u.val J%n) y.val z.val n 0 1) p) b tree
  rw [value]
  exact out

theorem fused_product (h : Connected C e false true ι exit)
    (odd : Odd n) (room : 3*n ≤ (2^K)^J) (size : 0<J)
    (x y z : ZMod n)
    (out : Runs C exit w (stack (row e J x
      (Mont.times (inverse K J n) x y+y) z) p) b tree) :
    Runs C (ι (beginMul K)) w (stack (row e J x y z) p) b (timed (ticks K J) tree) := by
  apply basic h odd.pos room size x.val y.val z.val (ZMod.val_lt _) (ZMod.val_lt _) y.val rfl
  have value : (y.val+trail K n x.val y.val J)%n = (Mont.times (inverse K J n) x y+y).val := by
    apply lifted
    rw [Nat.cast_add,ZMod.natCast_zmod_val,stored odd room,add_comm]
  change Runs C exit w (stack (rows e J x.val
    ((y.val+trail K n x.val y.val J)%n) z.val n 0 1) p) b tree
  rw [value]
  exact out

theorem mix (h : ∀ v, C (f v)=clean e .mix f exit v)
    (room : 3*n ≤ (2^K)^J) (x y z : ZMod n)
    (out : Runs C exit w (stack (row e J x (y+x) z) p) b tree) :
    Runs C (f (beginClean K)) w (stack (row e J x y z) p) b
      (timed (2*Mont.cycle K J) tree) := by
  have linked : Offset.Linked C e .mix (fun m t => f (m,t)) exit := fun m t => h (m,t)
  have dx := ZMod.val_lt x
  have dy := ZMod.val_lt y
  have pos := NeZero.pos n
  have fit : Offset.term .mix x.val y.val 0 < 3*n := by rw [Offset.term];omega
  apply Offset.run (z:=z.val) linked pos room fit (by omega) (by omega) (by omega) 1
  have v : (x.val+y.val)%n=(y+x).val := by
    apply lifted
    rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,add_comm]
  change Runs C exit w (stack (rows e J x.val ((x.val+y.val)%n) z.val n 0 1) p) b tree
  rw [v]
  exact out

end BitRace.PowerClass.Stretch.Sparse.Pulse
