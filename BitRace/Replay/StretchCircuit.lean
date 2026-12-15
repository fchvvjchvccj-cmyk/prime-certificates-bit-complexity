import BitRace.Replay.StretchOperation

/-! One fixed finite program for both digit values and all payload
lengths. The base sits in the third register. The final product on
an odd digit swaps the second and third lanes by a control-table
renaming, not by physically rearranging the stack. -/
namespace BitRace.PowerClass.Stretch.Sparse.Pulse
open Wheel Replay
variable {K J n : ℕ}

def flip (w : Lane K) : Lane K :=
  let (x,y,z,p,t,m) := w
  (x,z,y,p,t,m)

def alt (e : Wire K) : Wire K :=
  (Equiv.mk flip flip (by rintro ⟨_,_,_,_,_,_⟩;rfl)
    (by rintro ⟨_,_,_,_,_,_⟩;rfl)).trans e

theorem flipped (e : Wire K) (J x y z n t m : ℕ) :
    rows (alt e) J x z y n t m=rows e J x y z n t m := by
  induction J generalizing x y z n t m with
  | zero => rfl
  | succ J ih => rw [rows,rows,ih];rfl

theorem rotate (e : Wire K) (J : ℕ) (x y z : ZMod n) :
    row (alt e) J x z y = row e J x y z := flipped e _ _ _ _ _ _ _

inductive Addr (K : ℕ) where
  | driver (q : Drive.PC)
  | first (bit : Bool) (s : MulPC K)
  | square (bit : Bool) (s : MulPC K)
  | add (s : CleanPC K)
  | last (s : MulPC K)

noncomputable section
deriving instance Fintype for Addr
end

variable {S : Type} {C : S → Cmd S} {f : Addr K → S}
    {exit : S} {w a b : Bits} {tree : Tree} {e : Wire K}

def afterDouble (f : Addr K → S) (bit : Bool) :=
  if bit then f (.add (beginClean K)) else f (.driver .call)

def core (e : Wire K) (f : Addr K → S) (go : S) : Addr K → Cmd S
  | .driver d => Drive.instr (f ∘ Addr.driver) (fun j => f (.first j (beginMul K))) go d
  | .first j s => mul e false true (f ∘ Addr.first j) (f (.square j (beginMul K))) s
  | .square j s => mul e true false (f ∘ Addr.square j) (afterDouble f j) s
  | .add s => clean e .mix (f ∘ Addr.add) (f (.last (beginMul K))) s
  | .last s => mul (alt e) false false (f ∘ Addr.last) (f (.driver .call)) s

def Bind (C : S → Cmd S) (e : Wire K) (f : Addr K → S) (go : S) :=
  ∀ s, C (f s) = core e f go s

def fee (K J : ℕ) (bit : Bool) :=
  if bit then 3*ticks K J+2*Mont.cycle K J else 2*ticks K J

theorem fits (K J : ℕ) (bit : Bool) : fee K J bit ≤ Mont.brick K J := by
  unfold fee ticks Mont.brick
  split <;> simp only [add_mul,mul_add,Nat.mul_assoc] <;> omega

def frame (e : Wire K) (J : ℕ) (z : ZMod n) (v : ZMod n × ZMod n) :=
  stack (row e J v.1 v.2 z) []

theorem post (cs : List (Column K)) (a : Bits) : stack cs [] ++ a=stack cs a := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [stack_cons,List.cons_append,List.append_assoc,ih,stack_cons]

variable [NeZero n]

theorem callback (h : Bind C e f exit) (odd : Odd n) (room : 3*n ≤ (2^K)^J) (size : 0<J)
    (z : ZMod n) : Drive.Call C (f ∘ Addr.driver) (fun j => f (.first j (beginMul K)))
      (frame e J z) (Mont.advance (inverse K J n) z) (fun _ j => fee K J j) := by
  rintro ⟨x,y⟩ j w a b t r
  let x' := Mont.times (inverse K J n) x x
  let y' := Mont.times (inverse K J n) x y+y
  have front : Connected C e false true (f ∘ Addr.first j) (f (.square j (beginMul K))) :=
    fun u => h (.first j u)
  have sq : Connected C e true false (f ∘ Addr.square j) (afterDouble f j) :=
    fun u => h (.square j u)
  have tail : Connected C (alt e) false false (f ∘ Addr.last) (f (.driver .call)) :=
    fun u => h (.last u)
  have add : ∀ u, C ((f ∘ Addr.add) u)=clean e .mix (f ∘ Addr.add) (f (.last (beginMul K))) u :=
    fun u => h (.add u)
  rw [frame,post] at r ⊢
  have suffix : Runs C (afterDouble f j) w (stack (row e J x' y' z) a) b
      (timed (if j then 2*Mont.cycle K J+ticks K J else 0) t) := by
    cases j with
    | false => exact r
    | true =>
      have third : Runs C (f (.driver .call)) w
          (stack (row (alt e) J (Mont.times (inverse K J n) x' z) z (y'+x')) a) b t := by
        rw [rotate]
        exact r
      have finish := scaled tail odd room size x' z (y'+x') third
      rw [rotate] at finish
      exact (by rw [ite_eq_left rfl,timed_add];exact mix add room x' y' z finish)
  have p := scaled sq odd room size x y' z suffix
  have a0 := fused_product front odd room size x y z p
  rw [← timed_add,← timed_add] at a0
  dsimp only
  rw [show fee K J j = ticks K J+ticks K J+(if j then 2*Mont.cycle K J+ticks K J else 0)
       by cases j <;> simp [fee] <;> omega]
  exact a0

def table (e : Wire K) (go : S) (C : S → Cmd S) :
    Addr K ⊕ S → Cmd (Addr K ⊕ S)
  | .inl q => core e Sum.inl (Sum.inr go) q
  | .inr q => embed Sum.inr (C q)

theorem finite (K : ℕ) [Fintype S] : Nonempty (Fintype (Addr K ⊕ S)) :=
  ⟨inferInstance⟩

theorem exec (h : Bind C e f exit) (odd : Odd n) (room : 3*n ≤ (2^K)^J) (size : 0<J)
    (z : ZMod n) (key : Bits) (s : ZMod n × ZMod n)
    (out : Runs C exit w (frame e J z (key.reverse.foldl (Mont.advance (inverse K J n) z) s) ++ a) b tree) :
    Runs C (f (.driver .start)) w (Drive.put key (frame e J z s ++ a)) b
      (timed (6*key.length+3+
        Drive.spent (Mont.advance (inverse K J n) z) (fun _ j => fee K J j) key.reverse s) tree) :=
  Drive.machine (entry:=f ∘ Addr.driver) (work:=fun j => f (.first j (beginMul K)))
    (fun d => h (.driver d)) (callback h odd room size z) key s out

theorem result (e : Wire K) (odd : Odd n) (room : 3*n ≤ (2^K)^J) (size : 0<J)
    (x : ZMod n) (key : Bits)
    (out : Runs C exit w
      (frame e J ((((2^K)^J : ℕ) : ZMod n)*x)
        (Mont.pair (((2^K)^J : ℕ) : ZMod n) x (nat key)) ++ a) b tree) :
    let ρ := (((2^K)^J : ℕ) : ZMod n)
    Runs (table e exit C) (.inl (.driver .start)) w
      (Drive.put key (frame e J (ρ*x) (ρ*x,ρ) ++ a)) b
      (timed (6*key.length+3+Drive.spent (Mont.advance (inverse K J n) (ρ*x))
        (fun _ j => fee K J j) key.reverse (ρ*x,ρ)) tree) := by
  let ρ := (((2^K)^J : ℕ) : ZMod n)
  have unit : ρ*inverse K J n=1 := ZMod.coe_mul_inv_eq_one _
    (((Nat.coprime_two_left.mpr odd).pow_left _).pow_left _)
  have h : Bind (table e exit C) e Sum.inl (.inr exit) := fun _ => rfl
  apply exec h odd room size (ρ*x) key (ρ*x,ρ)
  rw [Mont.walk unit]
  exact relocate (L:=table e exit C) Sum.inr (fun _ => rfl) out

end BitRace.PowerClass.Stretch.Sparse.Pulse
