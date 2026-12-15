import BitRace.Replay.StretchInspect

/-! Insert the new composite exit after the square and batch filters.
The orbit flag is retained even across the residual test. The rejection
path halts false; only the other branch owes the original continuation. -/
namespace BitRace.PowerClass.Stretch.Sparse.Tunnel
open Wheel Replay Exchange Nineteen Fork
variable {S T U : Type} {K J x n m : ℕ} {I : Type} {A : Adapter I K (5*K+1) m}
    {C : S → Cmd S} {go : Bool → S} {w a b : Bits}

abbrev Cases (K : ℕ) (S : Type) := Bool × (Fork.PC K 15 11 ⊕ (Unit ⊕ S))

def tail (C : S → Cmd S) : Unit ⊕ S → Cmd (Unit ⊕ S)
  | .inl _ => .halt false
  | .inr s => embed Sum.inr (C s)

def send (go : Bool → S) (flag bad : Bool) : Unit ⊕ S :=
  if bad then .inl () else .inr (go flag)

def scene (A : Adapter I K (5*K+1) m) (e : Wire K) (go : Bool → S) (C : S → Cmd S) :=
  keyed (fun z => Fork.program A e 15 11 small large (send go z) (tail C))

def enter (K : ℕ) (S : Type) (z : Bool) : Cases K S :=
  (z,.inl (.count (.start (0,1))))

theorem finite (K : ℕ) [Fintype S] : Nonempty (Fintype (Cases K S)) := ⟨inferInstance⟩

def signal (K J n : ℕ) [NeZero n] := Fork.test K J 11 n small large

def cost (K J n t : ℕ) [NeZero n] :=
  Fork.bill K J small large + if signal K J n then 0 else t

def answer (K J n : ℕ) [NeZero n] (yes : Bool) := if signal K J n then false else yes

theorem negative [NeZero n] (odd : Odd n) (hit : signal K J n=true) : ¬n.Prime :=
  Fork.safe odd (by decide : Nat.Prime 11) small large payload.2.2.1 hit


theorem local_step [NeZero n] (e : Wire K) (hk : 0<K) (odd : Odd n) (pos : 1<n)
    (room : 3*n ≤ (2^K)^J) (size : 0<J) (stored : x<2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x))
    {yes z : Bool} {t : ℕ}
    (out : signal K J n=false → Runs C (go z) w
      (stack (Trim.frame A.raw J n x) a) b (timed t (.halt yes))) :
    Runs (scene A e go C) (enter K S z) w (stack (Trim.frame A.raw J n x) a) b
      (timed (cost K J n t) (.halt (answer K J n yes))) := by
  have back : Runs (tail C) (send go z (signal K J n)) w
      (stack (Trim.frame A.raw J n x) a) b
      (timed (if signal K J n then 0 else t) (.halt (answer K J n yes))) := by
    cases hit : signal K J n with
    | true =>
      rw [send,ite_eq_left rfl,ite_eq_left rfl,answer,ite_eq_left hit]
      exact .halt rfl
    | false =>
      rw [send,ite_eq_right (by decide : ¬false=true),ite_eq_right (by decide : ¬false=true),answer,ite_eq_right (by simp [hit])]
      exact relocate (L:=tail C) Sum.inr (fun _ => rfl) (out hit)
  obtain ⟨_,_,_,left,right,_⟩ := payload
  have r := Fork.machine (go:=send go z) (C:=tail C) e hk odd pos room size stored
    src small large left right back
  rw [cost,timed_add]
  exact keyed_run (L:=fun o => Fork.program A e 15 11 small large (send go o) (tail C)) (q:=z) r

def live (K J n : ℕ) [NeZero n] := Belt.live K J n ∧ signal K J n=false

def result (K J n : ℕ) [NeZero n] (yes : Bool) :=
  Belt.result K J n (answer K J n yes)

def clock (K J n t : ℕ) [NeZero n] := Belt.time K J n (cost K J n t)

theorem correct [NeZero n] (big : 152<2^K) (odd : Odd n) {yes : Bool}
    (rest : live K J n → (yes=true ↔ n.Prime)) :
    result K J n yes=true ↔ n.Prime := by
  apply Belt.correct big
  intro prev
  cases hit : signal K J n with
  | false =>
    rw [answer,ite_eq_right (by simp [hit])]
    exact rest ⟨prev,hit⟩
  | true =>
    rw [answer,ite_eq_left hit]
    exact iff_of_false (by decide) (negative odd hit)


theorem cap_iff [NeZero n] (hk : 16384≤K) (hb : 8*K≤n.size) (width : J=(n.size+K+1)/K)
    (t : ℕ) :
    clock K J n t ≤ 16*n.size^2/25 ↔
      (live K J n → Fork.bill K J small large+t ≤ Belt.residual K J n) := by
  rw [clock,Belt.exact_cap hk hb width]
  have b := Fork.price K J small large payload.2.2.2.2.2
  have r := Belt.reserve hk hb width
  cases hit : signal K J n with
  | true =>
    have cheap : Fork.bill K J small large ≤ Belt.residual K J n := by
      unfold Belt.residual Mux.space
      omega
    rw [cost,ite_eq_left hit,add_zero]
    exact iff_of_true (fun _ => cheap) (fun h => (by have := h.2;simp [hit] at this))
  | false =>
    rw [cost,ite_eq_right (by simp [hit])]
    exact ⟨fun h p => h p.1,fun h p => h ⟨p,hit⟩⟩

variable {j : Slot} {R : Rail}
    {E : Adapter Slot K (5*K+1) (19*(3*K+1)+K+2)}
    {B : Batch K (19*(3*K+1)+K+2) (5*K+1) (Unit ⊕ Cases K S) T}
    {D : Square (Return K (5*K+1) (Belt.Hub K (Cases K S) T)) U}

theorem integrated [NeZero n] (e : Wire K) (sq : D.RunsOnce R (2^(K/2))) (exec : Executes E B j)
    (hk : 0<K) (largeK : 5≤K) (even : 2 ∣ K) (big : 152<2^K) (odd : Odd n)
    (pos : 1<n) (width : J=(n.size+K+1)/K) (hx : x<2^K)
    (src : Source E.pro J n x (Trim.frame E.raw J n x))
    {t : ℕ} {yes : Bool}
    (back : live K J n →
      Runs C (go (Mux.hasOrbit (Mux.flag K J n))) w (stack (Trim.frame E.raw J n x) []) []
        (timed t (.halt yes))) :
    Runs (roundtrip D (R.codec hk E) (Mux.stage E B (enter K S) (scene E e go C))
      (.inl (.entry (true,none,Mux.initial)))) (.inl (.next true)) w
        (stack (Trim.frame E.raw J n x) []) []
        (timed (clock K J n t) (.halt (result K J n yes))) := by
  have size := (stream_time J n hk odd.pos width).1
  have room := (Burden.padding hk width).2
  apply Belt.trace sq exec (enter K S) hk largeK even big odd width hx src
  exact fun old => local_step e hk odd pos room size hx src (fun z => back ⟨old,z⟩)

end BitRace.PowerClass.Stretch.Sparse.Tunnel


/-! On an infinite progression of exponents these examples escape
both earlier filters and then genuinely reach the new exit. -/
namespace BitRace.PowerClass.Stretch.Sparse.Tunnel
open Fork Exchange Nineteen
variable {K J n : ℕ}

theorem square_clear (res : (n : ZMod 11)=2) : Screen.flag n=false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨_,t,eq⟩ := (Screen.iff_square n).mp hit
  have h := congrArg (fun u : ℕ => (u : ZMod 11)) eq
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,res] at h
  have neg : ∀ a : ZMod 11, (16:ZMod 11)*2+9≠a^2 := by decide +kernel
  exact neg _ h

theorem prior (res : (n : ZMod 11)=2) (low : n%2^K=1) : Belt.live K J n := by
  refine ⟨square_clear res,?_⟩
  rw [Mux.flag,Mux.inspect,Mux.which,low,show Mux.pick 1=false by decide +kernel,
    ite_eq_right (by decide)]
  split <;> decide

theorem passage [NeZero n] (hk : 16384≤K) (r t : ℕ)
    (link : K*(5*r+1)=10*t+4) (hn : n=sample ((2^K)^(5*r+1))) (hj : J=28*(5*r+1)+1) :
    Belt.live K J n ∧ ¬live K J n ∧ ¬n.Prime := by
  have residue : (n : ZMod 11)=2 := by
    rw [hn]
    exact value5 _ (pivot K (5*r) t link)
  obtain ⟨m,form,_⟩ := datum (K:=K) (by omega) (5*r)
  have orig : n%2^K=1 := by
    rw [hn,form,pow_succ',mul_assoc,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega : K≠0))]
  obtain ⟨_,odd,_,_,_,yes⟩ := family (by omega : 3≤K) _ _ link hn
  subst J
  have hit : signal K (28*(5*r+1)+1) n=true := yes
  exact ⟨prior residue orig,fun p => by have := p.2;simp [hit] at this,negative odd hit⟩

end BitRace.PowerClass.Stretch.Sparse.Tunnel
