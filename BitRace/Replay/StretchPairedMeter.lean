import BitRace.Replay.StretchPairedSextet

/-!
Charge both terminal branches on preassembled frames. A fixed K gives
a fixed command table, not a small deployable device. An injection of
the carry vectors already gives a lower bound on the size of this
particular unminimized numbering. The frozen race counts transitions, not
the cardinality of that numbering. A separate lower bound rules out
blindly iterating this full-width service on an unbounded chain.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Meter

open Replay Gearbox

variable {K J n b s : ℕ}

abbrev Control (K : ℕ) := (Sextet.Place K ⊕ ReadSigns.PC K) ⊕ Bool

def entry (K : ℕ) (high : Bool) : Control K :=
  if high then .inl (.inl (.inl (.entry ReadSigns.fresh)))
  else .inl (.inr (.entry ReadSigns.fresh))

def code (e : Wire K) : Control K → Cmd (Control K)
  | .inl (.inl i) => Sextet.code e (fun j => .inl (.inl j)) Sum.inr i
  | .inl (.inr i) => Trim.code (ReadSigns.rule (Sextet.view e)) (fun j => .inl (.inr j))
      (ReadSigns.target false Sum.inr) i
  | .inr v => .halt v

def result (high : Bool) (x y : ZMod n) :=
  if high then Sextet.verdict x y else ReadSigns.answer false x y 1

def fee (high : Bool) (K J : ℕ) :=
  if high then Sextet.cost K J else ReadSigns.cost K J

theorem execute [NeZero n] (e : Wire K) (high : Bool)
    (hk : 0<K) (pos : 0<J) (large : 1<n) (fit : n<(2^K)^J)
    (x y : ZMod n) (w p q : Bits) :
    Runs (code e) (entry K high) w (stack (Sextet.row e J x y) p) q
      (timed (fee high K J) (.halt (result high x y))) := by
  cases high with
  | false =>
    have h : Trim.Linked (code e) (ReadSigns.rule (Sextet.view e))
        (fun j => .inl (.inr j)) (ReadSigns.target false Sum.inr) :=
      fun _ => rfl
    exact Sextet.inspect false h pos large fit x y (.halt rfl)
  | true =>
    have h : ∀ i, code e (.inl (.inl i))=Sextet.code e (fun j => .inl (.inl j)) Sum.inr i :=
      fun _ => rfl
    exact Sextet.run (C:=code e) (f:=fun j => Sum.inl (Sum.inl j)) (go:=Sum.inr) h hk pos large fit x y (.halt rfl)

def inject (q : Horner.Table K) : Replay.Addr (Control K) :=
  let latch : Latch K := ⟨q,0,0,false,0⟩
  let place : Lathe.Place K := .inr (0,none,.entry latch)
  let row : Sextet.Place K := .inr (true,.inl (0,place))
  Replay.active (.inl (.inl row))

def extract : Replay.Addr (Control K) → Horner.Table K
  | .inl (.inl (.inl (.inr (_, .inl (_, .inr (_, _, .entry v)))))) => v.taps
  | _ => Horner.initial K

theorem numbered (e : Wire K) :
    ∃ k : ℕ, ∃ π : Replay.Addr (Control K) ≃ Fin (k+1),
      π (active (entry K true))=0 ∧ (4*2^K)^(2*2^K) ≤ k+1 ∧
      ∀ v : Bool,
        (compile π (code e) true (π (Replay.active (.inr v : Control K)))).1=0 ∧
        compile π (code e) false (π (Replay.active (.inr v : Control K)))=
          (2,false,fun t => π (Replay.finish (v && t.isNone))) ∧
        compile π (code e) false (π (Replay.finish v))=(0,v,fun _ => π (Replay.finish v)) := by
  obtain ⟨k,π,h⟩ := addresses (entry K true)
  refine ⟨k,π,h,?_,?_⟩
  · have inj : Function.Injective (@inject K) := fun x y eq =>
      show x=y from congrArg (@extract K) eq
    have t := Fintype.card_le_of_injective (π ∘ inject) (π.injective.comp inj)
    rwa [Horner.size,Fintype.card_fin] at t
  intro v
  rw [compile_at,compile_at,compile_at]
  exact ⟨rfl,rfl,rfl⟩

theorem width (hk : 16384≤K) (hb : 8*K≤b) (split : J=(b+K+1)/K) :
    9≤J ∧ b<K*J ∧ 7*(K*J)≤8*b := by
  have k : 0<K := by omega
  subst J
  have r := Nat.mod_add_div (b+K+1) K
  have a := Nat.mod_lt (b+K+1) k
  exact ⟨(Nat.le_div_iff_mul_le k).mpr (by omega),by omega,by omega⟩

theorem room (hk : 16384≤K) (hb : 8*K≤n.size) (split : J=(n.size+K+1)/K) :
    n<(2^K)^J := by
  rw [← pow_mul]
  exact Nat.size_le.mp (width hk hb split).2.1.le

theorem service (high : Bool) (hk : 16384≤K) (hb : 8*K≤b) (split : J=(b+K+1)/K) :
    32*(fee high K J+35*b+7)<b^2 := by
  obtain ⟨j,under,over⟩ := width hk hb split
  have unit : ReadSigns.cost K J≤21*(K*J) := by
    have low := Nat.mul_le_mul_right J hk
    rw [ReadSigns.cost,Nat.add_mul,Nat.mul_assoc 20]
    omega
  have upper : fee high K J≤(12*J+14)*ReadSigns.cost K J := by
    cases high with
    | true => exact le_rfl
    | false =>
      change ReadSigns.cost K J ≤ _
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (ReadSigns.cost K J)
        (show 1≤12*J+14 by omega)
  have cost := upper.trans (Nat.mul_le_mul (show 12*J+14≤14*J by omega) unit)
  have sq := Nat.mul_le_mul over over
  have big := Nat.mul_le_mul_right (K*J*J) hk
  have h : K*J≤K*J*J := Nat.le_mul_of_pos_right _ (by omega)
  have positive : 1≤K*J := by omega
  linarith only [sq,big,cost,h,under,positive]

theorem treeTime (t : ℕ) (v : Bool) (z : Bits) : (timed t (.halt v)).time z=t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [timed_succ,Tree.time,ih]

theorem charged (high : Bool) (hk : 16384≤K) (hb : 8*K≤b) (split : J=(b+K+1)/K)
    (v : Bool) (z : Bits) :
    32*((timed (fee high K J) (.halt v)).time z+1+(35*b+5))<b^2 := by
  rw [treeTime]
  have := service high hk hb split
  omega

theorem cheap (b : ℕ) :
    ∃ xs : List ℕ, path b xs ∧ ∀ k : ℕ, k≤1 → bill b xs k≤b^2 := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases small : b≤64
    · exact ⟨[],by simpa [path,edges] using small,fun _ _ => Nat.zero_le _⟩
    let y := b/2+2
    have empty : y<b := by unfold y;omega
    obtain ⟨ys,valid,price⟩ := ih y empty
    refine ⟨y::ys,⟨?_,?_⟩,?_⟩
    · have ending := valid.1
      rw [List.getLast?_cons] at ending
      rw [List.getLast?_cons_cons,List.getLast?_cons]
      exact ending
    · intro e h
      rcases List.mem_cons.mp (show e∈(b,y)::edges y ys from h) with rfl|tail
      · exact ⟨by change 64<b;omega,le_rfl,empty⟩
      exact valid.2 e tail
    intro k hk
    change b*(y-1+k)+bill y ys k ≤ b^2
    have c : 5*y≤3*b := by unfold y;omega
    have edge := Nat.mul_le_mul_left b c
    have tail := Nat.mul_le_mul c c
    have guard := Nat.mul_le_mul_left b (show y-1+k≤y by unfold y;omega)
    linarith only [edge,tail,price k hk,guard,Nat.zero_le (b*b)]

theorem obstruction (fits : b≤K*J) (many : K≤40*s) :
    ∃ xs : List ℕ, path b xs ∧ ∀ k : ℕ, k≤1 → bill b xs k ≤ s*Lathe.cost K J := by
  obtain ⟨xs,h,c⟩ := cheap b
  refine ⟨xs,h,?_⟩
  intro k hk
  apply (c k hk).trans
  have d : 20*(K*J)≤ReadSigns.cost K J := by
    rw [ReadSigns.cost,Nat.add_mul,Nat.mul_assoc 20]
    omega
  have minFee := Nat.mul_le_mul (show 2*J≤2*J+2 by omega) d
  have total := Nat.mul_le_mul_left s minFee
  have long := Nat.mul_le_mul_right (K*J*J) many
  change b^2 ≤ s*((2*J+2)*ReadSigns.cost K J)
  linarith only [Nat.mul_le_mul fits fits,total,long]

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Meter
