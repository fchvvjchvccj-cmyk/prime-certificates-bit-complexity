import BitRace.Replay.StretchProbe

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Probe
open Wheel Replay
variable {S I : Type} {K W J n x m : ℕ}
    {A : Adapter I K (5*K+1) m} {e : Wire K} {C : S → Cmd S}
    {go : Bool × Bool → S} {w a b : Bits} {tree : Tree}

variable {f : PC K W → S}

def hit [NeZero n] (K J : ℕ) (base : ZMod n) (key : Bits) :=
  (Atlas.hit K J base key,splitFlag (Mont.pair (Atlas.scale K J n) base (nat key)).2.val n)

theorem compute [NeZero n] (h : Linked C A e f go) (hk : 8≤K)
    (odd : Odd n) (room : 3*n ≤ (2^K)^J) (size : 0<J)
    (stored : x<2^K) (base : ZMod n) (key : Bits)
    (out : Runs C (go (hit K J base key)) w (stack (Trim.frame A.raw J n x) a) b tree) :
    let ρ := Atlas.scale K J n
    Runs C (f (.eval (low K x) (.driver .call))) w
      (Pulse.frame e J (ρ*base) (ρ*base,ρ) ++ a) (Drive.put key.reverse b)
      (timed (2*key.length+1+(key.map (Pulse.fee K J)).sum)
        (timed (Tail.price K J) tree)) := by
  let ρ := Atlas.scale K J n
  let g := f ∘ PC.eval (low K x)
  let exit := f (.back (.load (low K x) (.start first)))
  have unit : ρ*Pulse.inverse K J n=1 := ZMod.coe_mul_inv_eq_one _
    (((Nat.coprime_two_left.mpr odd).pow_left _).pow_left _)
  have lk : Pulse.Bind C e g exit := fun s => h (.eval (low K x) s)
  have job := Pulse.callback lk odd room size (ρ*base)
  have r : Runs C exit w (Pulse.frame e J (ρ*base)
      (key.reverse.foldl (Mont.advance (Pulse.inverse K J n) (ρ*base)) (ρ*base,ρ)) ++ a)
      b (timed (Tail.price K J) tree) := by
    rw [Mont.walk unit]
    have hx : Tail.Linked C A e (f ∘ PC.back) go := fun p => h (.back p)
    exact Tail.run hx hk size odd room stored (Mont.pair ρ base (nat key)).1
      (Mont.pair ρ base (nat key)).2 (ρ*base) out
  have call := Drive.walk (stop:=exit) (fun d => lk (.driver d)) job
    key.reverse (ρ*base,ρ) r
  rw [Atlas.paid,List.length_reverse,List.map_reverse,List.sum_reverse] at call
  exact call

theorem load [NeZero n] {base : ℕ} (h : Linked C A e f go) (hk : 8≤K)
    (odd : Odd n) (pos : 1<n) (room : 3*n ≤ (2^K)^J) (size : 0<J)
    (stored : x<2^K) (small : base<n) (key : Bits)
    (out : Runs C (go (hit K J (base : ZMod n) key)) w (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs C (f (.seed (low K x) (Dual.main K))) w
      (stack (Dual.pack e J base 1 n 1) a) (Drive.put key.reverse b)
      (timed (J*(2*Mont.cycle K J))
         (timed (2*key.length+1+(key.map (Pulse.fee K J)).sum)
           (timed (Tail.price K J) tree))) := by
  have job : Dual.Linked C e (fun u p => f (.seed (low K x) (u,p)))
      (f (.eval (low K x) (.driver .call))) := fun mode pc => h (.seed _ (mode,pc))
  apply Dual.scaled job pos (by omega) size small
  have r := compute h hk odd room size stored (base : ZMod n) key out
  dsimp only [Pulse.frame,Pulse.row] at r
  rw [Pulse.post] at r
  have ra : Dual.grow K n base J=(Atlas.scale K J n * (base : ZMod n)).val := by
    simpa only [Atlas.scale,ZMod.val_natCast,Nat.mod_eq_of_lt small] using Dual.cast K J (base : ZMod n)
  have rb : Dual.grow K n 1 J=(Atlas.scale K J n).val := by
    have e1 : (1:ZMod n).val=1 := by
      rw [← Nat.cast_one,ZMod.val_natCast,Nat.mod_eq_of_lt pos]
    simpa only [Atlas.scale,e1,mul_one] using Dual.cast K J (1 : ZMod n)
  rw [ra,rb]
  exact r

end BitRace.PowerClass.Stretch.Sparse.Descend.Probe
