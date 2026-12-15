import BitRace.Replay.StretchPairedLathe

/-!
Fixed terminal for the high branch of the sixteenth test. Two genuine
readback passes bracket six modular squarings, including negative paths.
The leading pair must already be in the indicated ordinary residue frame.
The row encoding is independent of input size; as in the EF18 Wire proof
(R0006), a permutation of the lanes changes only the control table.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Sextet

open Gearbox Replay

variable {K J n : ℕ}

def columns (m : ℕ) : Column m ≃ (Fin m → Bool) where
  toFun v i := v.val[i.val]'(by rw [v.property];exact i.isLt)
  invFun u := ⟨List.ofFn u,List.length_ofFn⟩
  left_inv := by
    rintro ⟨xs,rfl⟩
    exact Subtype.ext List.ofFn_getElem
  right_inv := by
    intro u
    funext i
    simp

theorem wire (K : ℕ) : Nonempty (Wire K) := by
  let _ : Fintype (Column (5*K+1)) := (List.finite_length_eq Bool (5*K+1)).fintype
  apply Fintype.card_eq.mp
  have h := Fintype.card_congr (columns (5*K+1))
  change Fintype.card (Column (5*K+1)) = Fintype.card (Fin (5*K+1) → Bool) at h
  rw [h,Fintype.card_fun]
  simp only [Lane,Block,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  rw [pow_succ,mul_comm 5 K,pow_mul]
  ring

def view (e : Wire K) : ReadSigns.View K := fun c =>
  let (x,y,z,n,_,_) := e.symm c
  (x,y,z,n)

theorem panel (e : Wire K) {x y z n : ℕ} (t m : ℕ)
    (hx : x<(2^K)^J) (hy : y<(2^K)^J) (hz : z<(2^K)^J) (hn : n<(2^K)^J) :
    ReadSigns.Panel (view e) (rows e J x y z n t m) x y z n := by
  induction J generalizing x y z n t m with
  | zero =>
    rw [Nat.lt_one_iff.mp hx,Nat.lt_one_iff.mp hy,Nat.lt_one_iff.mp hz,Nat.lt_one_iff.mp hn]
    exact .nil
  | succ J ih =>
    rw [rows]
    refine .cons (by simp only [view,Equiv.symm_apply_apply,col]) ?_
    exact ih _ _ (Gearbox.down (Nat.two_pow_pos _) hx) (Gearbox.down (Nat.two_pow_pos _) hy)
      (Gearbox.down (Nat.two_pow_pos _) hz) (Gearbox.down (Nat.two_pow_pos _) hn)

def swap (v : Lane K) : Lane K :=
  let (x,y,z,n,t,m) := v
  (y,x,z,n,t,m)

def opposite (e : Wire K) : Wire K :=
  (Equiv.mk swap swap (by rintro ⟨_,_,_,_,_,_⟩;rfl)
    (by rintro ⟨_,_,_,_,_,_⟩;rfl)).trans e

theorem swapRows (e : Wire K) (J x y z n t m : ℕ) :
    rows (opposite e) J y x z n t m=rows e J x y z n t m := by
  induction J generalizing x y z n t m with
  | zero => rfl
  | succ J ih => rw [rows,rows,ih];rfl

def row (e : Wire K) (J : ℕ) (x y : ZMod n) := rows e J x.val y.val 1 n 0 1

theorem exchange (e : Wire K) (J : ℕ) (x y : ZMod n) :
    row (opposite e) J y x=row e J x y := swapRows e _ _ _ _ _ _ _

abbrev Trip (K : ℕ) := Fin 3 × Lathe.Place K
abbrev Place (K : ℕ) :=
  ReadSigns.PC K ⊕ (Bool × (Trip K ⊕ (Trip K ⊕ ReadSigns.PC K)))

variable {S : Type} {C : S → Cmd S} {e : Wire K} {exit : S} {go : Bool → S}
  {w p b : Bits} {tree : Tree}

def later (g : Trip K → S) (exit : S) (i : Fin 3) :=
  if h : i.val+1<3 then g (⟨i.val+1,h⟩,Lathe.port K true) else exit

def portion (e : Wire K) (g : Trip K → S) (exit : S) (t : Trip K) :=
  Lathe.code e true (fun c => g (t.1,c)) (later g exit t.1) t.2

def entrance (K : ℕ) : Trip K := (0,Lathe.port K true)

def left (f : Place K → S) (live : Bool) (i : Trip K) : S :=
  f (.inr (live,.inl i))

def right (f : Place K → S) (live : Bool) (i : Trip K) : S :=
  f (.inr (live,.inr (.inl i)))

def closing (f : Place K → S) (live : Bool) (i : ReadSigns.PC K) : S :=
  f (.inr (live,.inr (.inr i)))

def start (f : Place K → S) (live : Bool) := left f live (entrance K)

def finish (go : Bool → S) (live confirm : Bool) := go (live && confirm)

def code (e : Wire K) (f : Place K → S) (go : Bool → S) : Place K → Cmd S
  | .inl c => Trim.code (ReadSigns.rule (view e)) (f ∘ Sum.inl)
      (ReadSigns.target true (start f)) c
  | .inr (live,.inl i) => portion e (left f live) (right f live (entrance K)) i
  | .inr (live,.inr (.inl i)) => portion (opposite e) (right f live)
      (closing f live (.entry ReadSigns.fresh)) i
  | .inr (live,.inr (.inr c)) => Trim.code (ReadSigns.rule (view e)) (closing f live)
      (ReadSigns.target false (finish go live)) c

def cost (K J : ℕ) := (12*J+14)*ReadSigns.cost K J

def verdict (x y : ZMod n) :=
  ReadSigns.answer true x y 1 && ReadSigns.answer false (x^8) (y^8) 1

theorem finite (K : ℕ) : Nonempty (Fintype (Place K)) := ⟨inferInstance⟩

def terminal (e : Wire K) : Place K ⊕ Bool → Cmd (Place K ⊕ Bool)
  | .inl i => code e Sum.inl Sum.inr i
  | .inr flag => .halt flag

theorem converter (high : (n-1)%32=0) (x y : ZMod n) :
    verdict (x^((n-1)/16)) (y^((n-1)/16)) =
      (ReadSigns.answer true (x^((n-1)/16)) (y^((n-1)/16)) 1 &&
        ReadSigns.answer false (x^((n-1)/2)) (y^((n-1)/2)) 1) := by
  rw [verdict,← pow_mul,← pow_mul,show (n-1)/16*8=(n-1)/2 by omega]

section Arithmetic

variable [NeZero n]

theorem inspect (head : Bool) {f : ReadSigns.PC K → S}
    (h : Trim.Linked C (ReadSigns.rule (view e)) f (ReadSigns.target head go))
    (pos : 0<J) (large : 1<n) (fit : n<(2^K)^J) (x y : ZMod n)
    (out : Runs C (go (ReadSigns.answer head x y 1)) w (stack (row e J x y) p) b tree) :
    Runs C (f (.entry ReadSigns.fresh)) w (stack (row e J x y) p) b
      (timed (ReadSigns.cost K J) tree) := by
  have visible : ReadSigns.Panel (view e) (row e J x y) x.val y.val (1 : ZMod n).val n := by
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt large]
    exact panel e 0 1 ((ZMod.val_lt _).trans fit) ((ZMod.val_lt _).trans fit)
      (large.trans fit) fit
  have len : (row e J x y).length=J := count e _ _ _ _ _ _ _
  have live : row e J x y≠[] := by intro h0;rw [h0,List.length_nil] at len;omega
  have t := ReadSigns.run head h live x y 1 visible out
  rwa [len] at t

theorem one {g : Lathe.Place K → S} (h : Lathe.Linked C e true g exit)
    (hk : 0<K) (pos : 0<J) (fit : n<(2^K)^J) (x y : ZMod n)
    (out : Runs C exit w (stack (row e J (x*x) y) p) b tree) :
    Runs C (g (Lathe.port K true)) w (stack (row e J x y) p) b
      (timed (Lathe.cost K J) tree) := by
  apply Lathe.run h hk pos (ZMod.val_lt x) (ZMod.val_lt y) fit
  rw [row,ZMod.val_mul] at out
  exact out

theorem three {g : Trip K → S} (h : ∀ i, C (g i)=portion e g exit i)
    (hk : 0<K) (pos : 0<J) (fit : n<(2^K)^J) (x y : ZMod n)
    (out : Runs C exit w (stack (row e J (x^8) y) p) b tree) :
    Runs C (g (entrance K)) w (stack (row e J x y) p) b
      (timed (3*Lathe.cost K J) tree) := by
  have r (i : Fin 3) : Lathe.Linked C e true (fun t => g (i,t)) (later g exit i) :=
    fun t => h (i,t)
  have shape : x^8=((x^2)^2)^2 :=
    (pow_mul x (2*2) 2).trans (congrArg (fun u : ZMod n => u^2) (pow_mul x 2 2))
  rw [shape] at out
  simp only [sq] at out
  have z := one (r 2) hk pos fit ((x*x)*(x*x)) y out
  have v := one (r 1) hk pos fit (x*x) y z
  have t := one (r 0) hk pos fit x y v
  rw [show 3*Lathe.cost K J = Lathe.cost K J+(Lathe.cost K J+Lathe.cost K J) by omega,
    timed_add,timed_add]
  exact t

theorem run {f : Place K → S} (h : ∀ i, C (f i)=code e f go i)
    (hk : 0<K) (pos : 0<J) (large : 1<n) (fit : n<(2^K)^J) (x y : ZMod n)
    (out : Runs C (go (verdict x y)) w (stack (row e J (x^8) (y^8)) p) b tree) :
    Runs C (f (.inl (.entry ReadSigns.fresh))) w (stack (row e J x y) p) b
      (timed (cost K J) tree) := by
  let live := ReadSigns.answer true x y 1
  have A : Trim.Linked C (ReadSigns.rule (view e)) (f ∘ Sum.inl)
      (ReadSigns.target true (start f)) := fun i => h (.inl i)
  have D : Trim.Linked C (ReadSigns.rule (view e)) (closing f live)
      (ReadSigns.target false (finish go live)) := fun i => h (.inr (live,.inr (.inr i)))
  have B : ∀ i, C (left f live i)=portion e (left f live) (right f live (entrance K)) i :=
    fun i => h (.inr (live,.inl i))
  have E : ∀ i, C (right f live i)=portion (opposite e) (right f live)
      (closing f live (.entry ReadSigns.fresh)) i := fun i => h (.inr (live,.inr (.inl i)))
  have check := inspect false D pos large fit (x^8) (y^8) out
  rw [← exchange e] at check
  have vy := three E hk pos fit y (x^8) check
  rw [exchange] at vy
  have vx := three B hk pos fit x y vy
  have done := inspect true A pos large fit x y vx
  have fee : cost K J=ReadSigns.cost K J+
      (3*Lathe.cost K J+(3*Lathe.cost K J+ReadSigns.cost K J)) := by
    unfold cost Lathe.cost
    rw [Nat.add_mul,Nat.add_mul (2*J),Nat.mul_assoc 12,Nat.mul_assoc 2 J]
    omega
  rw [fee,timed_add,timed_add,timed_add]
  exact done

theorem terminalRun (e : Wire K) (hk : 0<K) (pos : 0<J)
    (large : 1<n) (fit : n<(2^K)^J) (x y : ZMod n) (w p b : Bits) :
    Runs (terminal e) (.inl (.inl (.entry ReadSigns.fresh))) w (stack (row e J x y) p) b
      (timed (cost K J) (.halt (verdict x y))) := by
  have h : ∀ i, terminal e (.inl i)=code e Sum.inl Sum.inr i := fun _ => rfl
  exact run (f:=Sum.inl) (go:=Sum.inr) h hk pos large fit x y (.halt rfl)

end Arithmetic

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Sextet
