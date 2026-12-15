import BitRace.Replay.StretchPairedRaster

/-!
Restrict replay to an invariant finite subset without even one extra tick.
The old state is a mathematical index in the construction of the finite
new command table. It is not fetched from the input or a witness. Both
coin successors, all optional symbols, and all buffer positions are checked.
In particular the affine carry invariant survives a full or short buffer.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Prune

open Replay

variable {S T U V Q R : Type} {m u K : ℕ}

structure Lens (S T : Type) where
  ok : S → Prop
  slim : S → T
  full : T → S
  back : ∀ s, ok s → full (slim s)=s

def identity (S : Type) : Lens S S := ⟨fun _ => True,id,id,fun _ _ => rfl⟩

def fork (a : Lens S T) (b : Lens U V) : Lens (S ⊕ U) (T ⊕ V) where
  ok := Sum.elim a.ok b.ok
  slim := Sum.map a.slim b.slim
  full := Sum.map a.full b.full
  back := by
    rintro (s|s) h
    · exact congrArg Sum.inl (a.back s h)
    exact congrArg Sum.inr (b.back s h)

def keep (U : Type) (a : Lens S T) : Lens (U × S) (U × T) where
  ok p := a.ok p.2
  slim p := (p.1,a.slim p.2)
  full p := (p.1,a.full p.2)
  back p h := Prod.ext rfl (a.back p.2 h)

def clean (ok : S → Prop) : Cmd S → Prop
  | .halt _ => True
  | .read j => ∀ x, ok (j x)
  | .toss j => ∀ x, ok (j x)
  | .putA _ s => ok s
  | .putB _ s => ok s
  | .getA j => ∀ x, ok (j x)
  | .getB j => ∀ x, ok (j x)

def prune (a : Lens S T) (C : S → Cmd S) : T → Cmd T :=
  fun t => embed a.slim (C (a.full t))

theorem simulate {s : S} {x y z : Bits} {tree : Tree} {C : S → Cmd S}
    (a : Lens S T) (stable : ∀ i, a.ok i → clean a.ok (C i))
    (valid : a.ok s) (r : Runs C s x y z tree) :
    Runs (prune a C) (a.slim s) x y z tree := by
  induction r with
  | halt h => exact .halt (by rw [prune,a.back _ valid,h];rfl)
  | read h _ ih =>
    have t := stable _ valid
    rw [h,clean] at t
    exact .read (by rw [prune,a.back _ valid,h];rfl) (ih (t _))
  | toss h _ _ ih jh =>
    have t := stable _ valid
    rw [h,clean] at t
    exact .toss (by rw [prune,a.back _ valid,h];rfl) (ih (t false)) (jh (t true))
  | putA h _ ih =>
    have t := stable _ valid
    rw [h,clean] at t
    exact .putA (by rw [prune,a.back _ valid,h];rfl) (ih t)
  | putB h _ ih =>
    have t := stable _ valid
    rw [h,clean] at t
    exact .putB (by rw [prune,a.back _ valid,h];rfl) (ih t)
  | getA h _ ih =>
    have t := stable _ valid
    rw [h,clean] at t
    exact .getA (by rw [prune,a.back _ valid,h];rfl) (ih (t _))
  | getB h _ ih =>
    have t := stable _ valid
    rw [h,clean] at t
    exact .getB (by rw [prune,a.back _ valid,h];rfl) (ih (t _))

def item : Trim.PC Q m u → Q
  | .entry q | .scan q | .pull q _ | .send q _ _ | .tag q | .turn q
  | .pop q _ | .flag q _ | .drop q _ | .take q _ | .give q _ _ => q

def relabel (f : Q → R) : Trim.PC Q m u → Trim.PC R m u
  | .entry q => .entry (f q)
  | .scan q => .scan (f q)
  | .pull q s => .pull (f q) s
  | .send q b s => .send (f q) b s
  | .tag q => .tag (f q)
  | .turn q => .turn (f q)
  | .pop q b => .pop (f q) b
  | .flag q b => .flag (f q) b
  | .drop q i => .drop (f q) i
  | .take q i => .take (f q) i
  | .give q i b => .give (f q) i b

def phase (a : Lens Q R) (m u : ℕ) : Lens (Trim.PC Q m u) (Trim.PC R m u) where
  ok p := a.ok (item p)
  slim := relabel a.slim
  full := relabel a.full
  back := by
    intro p h
    cases p <;> simp only [item] at h <;> simp only [relabel,a.back _ h]

variable {A : Trim.Rule Q m u} {good : Q → Prop} {ok : S → Prop}

theorem receive (h : ∀ q c, good q → good (A q c).1)
    {q} (okq : good q) (s : Bits) : good (item (Trim.receive A q s)) := by
  unfold Trim.receive
  split
  · exact h _ _ okq
  exact okq

theorem skip (q : Q) (i : Fin (u+1)) : item (Trim.skip (m:=m) q i) = q := by
  unfold Trim.skip
  split <;> rfl

theorem trim {f : Trim.PC Q m u → S} {go : Q → S}
    (step : ∀ q c, good q → good (A q c).1)
    (inside : ∀ i, good (item i) → ok (f i)) (leave : ∀ q, good q → ok (go q))
    (i : Trim.PC Q m u) (h : good (item i)) : clean ok (Trim.code A f go i) := by
  cases i with
  | entry q => exact inside (.scan q) h
  | scan q =>
    rw [Trim.code,clean]
    intro o
    apply inside
    split
    · exact receive step h _
    exact h
  | pull q s =>
    rw [Trim.code,clean]
    intro o
    exact inside _ (receive step h _)
  | send q b s =>
    rw [Trim.code]
    split
    · exact inside (.tag q) h
    exact inside (.send q b _) h
  | tag q => exact inside (.scan q) h
  | turn q => exact inside (.pop q false) h
  | pop q b =>
    rw [Trim.code,clean]
    intro o
    split
    · exact inside (.flag q b) h
    exact leave q h
  | flag q b =>
    rw [Trim.code,clean]
    intro o
    apply inside
    split
    · exact h
    rw [skip]
    exact h
  | drop q i =>
    rw [Trim.code,clean]
    intro o
    apply inside
    rw [skip]
    exact h
  | take q i =>
    rw [Trim.code]
    split
    · exact inside (.pop q true) h
    rw [clean]
    intro o
    exact inside (.give q _ _) h
  | give q i b => exact inside (.take q i) h

theorem ordinary {f : Trim.PC Q m u → S} {go : Q → S}
    (inside : ∀ i, ok (f i)) (leave : ∀ q, ok (go q))
    (i : Trim.PC Q m u) : clean ok (Trim.code A f go i) :=
  trim (good:=fun _ => True) (fun _ _ _ => trivial) (fun j _ => inside j)
    (fun q _ => leave q) i trivial

abbrev Register (K : ℕ) := Raster.Tiny K × Block K × Block K × Bool × Block K

def register (K : ℕ) : Lens (Gearbox.Latch K) (Register K) where
  ok a := Raster.Affine a.taps
  slim a := (Raster.pack a.taps,a.rem,a.prev,a.flag,a.feed)
  full s := ⟨Raster.unpack s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2⟩
  back := by
    rintro ⟨q,l,z,b,r⟩ h
    exact congrArg (fun v => Gearbox.Latch.mk v l z b r) (Raster.exactRead h)

theorem first (K : ℕ) : (register K).ok (Gearbox.blank K) := Raster.start K

theorem step (e : Gearbox.Wire K) (a : Block K) (d : Option (Horner.Guess K))
    (q : Gearbox.Latch K) (c : Column (5*K+1)) (h : (register K).ok q) :
    (register K).ok (Gearbox.rule e a d q c).1 :=
  Raster.transition h a (e.symm c).1 (e.symm c).2.2.2.1 q.rem

theorem registers (K : ℕ) : Fintype.card (Register K) ≤ 160*(2^K)^8 := by
  have count (A : Type) [Fintype A] (h : Fintype.card A ≤ 80*(2^K)^5) :
      Fintype.card (A × Block K × Block K × Bool × Block K) ≤ 160*(2^K)^8 := by
    simp only [Block,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    linarith only [Nat.mul_le_mul_right (2*(2^K)^3) h]
  exact count (Raster.Tiny K) (Raster.compact K).1

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Prune
