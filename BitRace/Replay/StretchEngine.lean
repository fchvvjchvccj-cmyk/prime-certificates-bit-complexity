import BitRace.Replay.StretchBootstrap

/-! One fixed table, not one table per exponent. Besides the current
finite subroutine state, the only stored data between input and output
are the low digit of the sample and the most recent branch result. -/
namespace BitRace.PowerClass.Stretch.Sparse.Atlas
open Wheel Replay
variable {S I : Type} {K J n x m : ℕ} {A : Adapter I K (5*K+1) m}
  {C : S → Cmd S} {go : Bool → S}
  {e : Wire K} {w a b : Bits} {tree : Tree}

inductive PC (K : ℕ) where
  | prefixer (p : Ship.PC)
  | read (p : Slide.PC (Bool × Block K) (5*K+1))
  | seed (x : Block K) (p : Dual.PC K)
  | evaluate (x : Block K) (p : Pulse.Addr K)
  | answer (p : Slide.PC (Block K × Bool) (5*K+1))

noncomputable section
deriving instance Fintype for PC
end

def code (A : Adapter I K (5*K+1) m) (e : Wire K) (f : PC K → S) (go : Bool → S) :
    PC K → Cmd S
  | .prefixer p => Ship.code (f ∘ PC.prefixer) (f (.read (.start (true,0)))) p
  | .read p => Slide.code (Book.entryRule A e) (f ∘ PC.read)
      (fun q => f (.seed q.2 (Dual.main K))) p
  | .seed x p => Dual.code e (f ∘ PC.seed x) (f (.evaluate x (.driver .call))) p
  | .evaluate x p => Pulse.core e (f ∘ PC.evaluate x) (f (.answer (.start (x,true)))) p
  | .answer p => Slide.code (Book.finish A e) (f ∘ PC.answer) (go ∘ Prod.snd) p

variable {f : PC K → S}

def Linked (L : S → Cmd S) (A : Adapter I K (5*K+1) m)
    (e : Wire K) (f : PC K → S) (go : Bool → S) :=
  ∀ s, L (f s)=code A e f go s

def scale (K J n : ℕ) := (((2^K)^J : ℕ) : ZMod n)

def charge (K J : ℕ) (key : Bits) := 6*key.length+3+Ship.tax key.reverse+
  (2*J+2)*Mont.cycle K J+(key.map (Pulse.fee K J)).sum

theorem paid {Z : Type} (op : Z → Bool → Z) (K J : ℕ) (u : Z) (key : Bits) :
    Drive.spent op (fun _ d => Pulse.fee K J d) key u=(key.map (Pulse.fee K J)).sum := by
  induction key generalizing u with
  | nil => rfl
  | cons j js ih => rw [Drive.spent,ih,List.map_cons,List.sum_cons]

theorem late [NeZero n] (h : Linked C A e f go) (room : 3*n ≤ (2^K)^J)
    (stored : x<2^K) (z : ZMod n) (t : ZMod n × ZMod n)
    (out : Runs C (go (decide (t.2.val=0))) w
      (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs C (f (.answer (.start (low K x,true)))) w (Pulse.frame e J z t ++ a) b
      (timed (Mont.cycle K J) tree) := by
  let src := Pulse.row e J t.1 t.2 z
  let dest := Trim.frame A.raw J n x
  let v := Slide.flow (Book.finish A e) (low K x,true) src
  have fit : t.2.val<(2^K)^J := by have := ZMod.val_lt t.2;omega
  obtain ⟨restore,ans⟩ := Book.undo (n:=n) A e stored fit t.1.val z.val 0 1 true
  have l : src.length=J := len e _ _ _ _ _ _ _
  have u : Slide.Linked C (Book.finish A e) (f ∘ PC.answer) (go ∘ Prod.snd) :=
    fun p => h (.answer p)
  have z' : Runs C ((go ∘ Prod.snd) v.1) w (stack dest a) b tree := by
    change Runs C (go v.1.2) _ _ _ _
    rw [show v.1.2=_ from ans,Bool.true_and]
    exact out
  have r := Slide.stage (q:=(low K x,true)) u src dest (Prod.ext rfl restore)
    ((Trim.frame_length A.raw J n x).trans l.symm) z'
  rw [l] at r
  rw [Pulse.frame,Pulse.post]
  exact r

def hit [NeZero n] (K J : ℕ) (base : ZMod n) (key : Bits) :=
  decide ((Mont.pair (scale K J n) base (nat key)).2.val=0)

theorem compute [NeZero n] (h : Linked C A e f go)
    (odd : Odd n) (room : 3*n ≤ (2^K)^J) (size : 0<J)
    (stored : x<2^K) (base : ZMod n) (key : Bits)
    (out : Runs C (go (hit K J base key)) w (stack (Trim.frame A.raw J n x) a) b tree) :
    let ρ := scale K J n
    Runs C (f (.evaluate (low K x) (.driver .call))) w
      (Pulse.frame e J (ρ*base) (ρ*base,ρ) ++ a) (Drive.put key.reverse b)
      (timed (2*key.length+1+(key.map (Pulse.fee K J)).sum)
        (timed (Mont.cycle K J) tree)) := by
  let ρ := scale K J n
  let g := f ∘ PC.evaluate (low K x)
  let exit := f (.answer (.start (low K x,true)))
  have unit : ρ*Pulse.inverse K J n=1 := ZMod.coe_mul_inv_eq_one _
    (((Nat.coprime_two_left.mpr odd).pow_left _).pow_left _)
  have lk : Pulse.Bind C e g exit := fun s => h (.evaluate (low K x) s)
  have job := Pulse.callback lk odd room size (ρ*base)
  have r : Runs C exit w (Pulse.frame e J (ρ*base)
      (key.reverse.foldl (Mont.advance (Pulse.inverse K J n) (ρ*base)) (ρ*base,ρ)) ++ a)
      b (timed (Mont.cycle K J) tree) := by
    rw [Mont.walk unit]
    exact late h room stored (ρ*base) (Mont.pair ρ base (nat key)) out
  have call := Drive.walk (stop:=exit) (fun d => lk (.driver d)) job
    key.reverse (ρ*base,ρ) r
  rw [paid,List.length_reverse,List.map_reverse,List.sum_reverse] at call
  exact call

theorem load [NeZero n] {base : ℕ} (h : Linked C A e f go)
    (odd : Odd n) (pos : 1<n) (room : 3*n ≤ (2^K)^J) (size : 0<J)
    (stored : x<2^K) (small : base<n) (key : Bits)
    (out : Runs C (go (hit K J (base : ZMod n) key)) w (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs C (f (.seed (low K x) (Dual.main K))) w
      (stack (Dual.pack e J base 1 n 1) a) (Drive.put key.reverse b)
      (timed (J*(2*Mont.cycle K J))
         (timed (2*key.length+1+(key.map (Pulse.fee K J)).sum)
           (timed (Mont.cycle K J) tree))) := by
  have job : Dual.Linked C e (fun u p => f (.seed (low K x) (u,p)))
      (f (.evaluate (low K x) (.driver .call))) := fun mode pc => h (.seed _ (mode,pc))
  apply Dual.scaled job pos (by omega) size small
  have r := compute h odd room size stored (base : ZMod n) key out
  dsimp only [Pulse.frame,Pulse.row] at r
  rw [Pulse.post] at r
  have ra : Dual.grow K n base J=(scale K J n * (base : ZMod n)).val := by
    simpa only [scale,ZMod.val_natCast,Nat.mod_eq_of_lt small] using Dual.cast K J (base : ZMod n)
  have rb : Dual.grow K n 1 J=(scale K J n).val := by
    have e1 : (1:ZMod n).val=1 := by
      rw [← Nat.cast_one,ZMod.val_natCast,Nat.mod_eq_of_lt pos]
    simpa only [scale,e1,mul_one] using Dual.cast K J (1 : ZMod n)
  rw [ra,rb]
  exact r

theorem engine [NeZero n] (h : Linked C A e f go)
    (hk : 0<K) (odd : Odd n) (pos : 1<n) (room : 3*n ≤ (2^K)^J) (size : 0<J)
    (stored : x<2^K) (small : x<n)
    (src : Source A.pro J n x (Trim.frame A.raw J n x)) (key : Bits)
    (out : Runs C (go (hit K J (x : ZMod n) key)) w (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs C (f (.prefixer (.head .start))) w
      (Drive.put key (stack (Trim.frame A.raw J n x) a)) b
      (timed (charge K J key) tree) := by
  have r := load h odd pos room size stored small key out
  have enc := Book.seed e hk src true 0
  simp only [ite_eq_right size.ne',true_and,ite_eq_left size,Bool.toNat_true] at enc
  have job : Slide.Linked C (Book.entryRule A e) (f ∘ PC.read)
      (fun q => f (.seed q.2 (Dual.main K))) := fun p => h (.read p)
  have width := Trim.frame_length A.raw J n x
  have arity : (Dual.pack e J x 1 n 1).length=J := len e _ _ _ _ _ _ _
  have move := Slide.stage (q:=(true,0)) (next:=(false,low K x)) job _ _ enc
    (arity.trans width.symm) r
  have all := Ship.dispatch (f:=f ∘ PC.prefixer) (go:=f (.read (.start (true,0))))
    (fun p => h (.prefixer p)) key move
  rw [width,← timed_add,← timed_add,← timed_add,← timed_add] at all
  rw [show charge K J key=4*key.length+2+Ship.tax key.reverse+Mont.cycle K J+
    J*(2*Mont.cycle K J)+(2*key.length+1+(key.map (Pulse.fee K J)).sum)+Mont.cycle K J
    by unfold charge;ring]
  exact all

def program (A : Adapter I K (5*K+1) m) (e : Wire K) (exit : Bool → S) (L : S → Cmd S) :
    PC K ⊕ S → Cmd (PC K ⊕ S)
  | .inl q => code A e Sum.inl (Sum.inr ∘ exit) q
  | .inr s => embed Sum.inr (L s)

theorem finite (K : ℕ) [Fintype S] : Nonempty (Fintype (PC K ⊕ S)) :=
  ⟨inferInstance⟩

theorem physical [NeZero n] (e : Wire K) (hk : 0<K) (odd : Odd n) (pos : 1<n)
    (room : 3*n ≤ (2^K)^J) (size : 0<J) (stored : x<2^K) (small : x<n)
    (src : Source A.pro J n x (Trim.frame A.raw J n x)) (key : Bits)
    (out : Runs C (go (hit K J (x : ZMod n) key)) w (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs (program A e go C) (.inl (.prefixer (.head .start))) w
      (Drive.put key (stack (Trim.frame A.raw J n x) a)) b
      (timed (charge K J key) tree) :=
  engine (f:=Sum.inl) (go:=Sum.inr ∘ go) (fun _ => rfl) hk odd pos room size stored small src key
    (relocate (L:=program A e go C) Sum.inr (fun _ => rfl) out)

end BitRace.PowerClass.Stretch.Sparse.Atlas

/-! Exact allowance includes initial scaling in both registers and
restoration. No asymptotic order or free operation is used. -/
namespace BitRace.PowerClass.Stretch.Sparse.Atlas
open Exchange Nineteen
variable {K J n : ℕ}

theorem all_fees (K J : ℕ) (key : Bits) :
    (key.map (Pulse.fee K J)).sum ≤ key.length*((3*J+8)*Mont.cycle K J) := by
  induction key with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    refine Nat.add_le_add ih ?_
    cases x <;> simp [Pulse.fee,Pulse.ticks,add_mul,mul_assoc] <;> omega

theorem raw_price (K J : ℕ) (key : Bits) :
    charge K J key ≤ 6*key.length+7+(3*key.length*J+8*key.length+2*J+2)*Mont.cycle K J := by
  have tax : Ship.tax key.reverse ≤ 4 := by cases key.reverse <;> simp [Ship.tax]
  have bill := all_fees K J key
  rw [charge]
  calc
    _ ≤ 6*key.length+3+4+(2*J+2)*Mont.cycle K J+
       key.length*((3*J+8)*Mont.cycle K J) := by omega
    _ = _ := by ring

theorem cap64 (K J : ℕ) (key : Bits) (short : key.length≤64) :
    charge K J key ≤ 5*nineteen K J := by
  have limit := Nat.mul_le_mul_right (Mont.cycle K J)
    (show 3*key.length*J+8*key.length+2*J+2 ≤ 194*J+514 by
      have lead := Nat.mul_le_mul_right J (Nat.mul_le_mul_left 3 short)
      omega)
  have h : charge K J key ≤ 391+(194*J+514)*Mont.cycle K J := by
    have := raw_price K J key
    omega
  refine h.trans ?_
  rw [nineteen_eq,Mont.cycle]
  exact (Nat.le_add_right _ ((760*K+218)*J^2+(5530*K+1202)*J+(10540*K+1713))).trans_eq
    (by ring)

theorem scaled_cap (hk : 16384≤K) (hb : 8*K ≤ n.size) (size : J=(n.size+K+1)/K)
    (key : Bits) (short : nat key < 2^65) {t : ℕ} (paid : t≤n.size^2/400) :
    Belt.time K J n (charge K J key+t) ≤ 16*n.size^2/25 := by
  have sh : key.length < 65 := (Nat.lt_size.mpr (low_bits key)).trans_le (Nat.size_le.mpr short)
  have bill := cap64 K J key (by omega)
  have room := Belt.reserve hk hb size
  apply (Belt.exact_cap hk hb size _).mpr
  intro _
  unfold Belt.residual Mux.space
  omega

end BitRace.PowerClass.Stretch.Sparse.Atlas
