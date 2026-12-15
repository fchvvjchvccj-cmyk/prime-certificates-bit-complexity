import BitRace.Replay.StretchQuickClock

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Quick
open Wheel Replay Exchange Nineteen Fork
variable {S T U : Type} {K J x n : ℕ} {C : S → Cmd S} {go : Bool → S} {w : Bits}

variable {j : Slot} {R : Rail}
    {E : Adapter Slot K (5*K+1) (19*(3*K+1)+K+2)}
    {B : Batch K (19*(3*K+1)+K+2) (5*K+1) (Unit ⊕ Cases K S) T}
    {D : Square (Return K (5*K+1) (Belt.Hub K (Cases K S) T)) U}

theorem integrated [NeZero n] (e : Wire K) (sq : D.RunsOnce R (2^(K/2))) (exec : Executes E B j)
    (hk : 0<K) (largeK : 8≤K) (even : 2 ∣ K) (big : 152<2^K) (odd : Odd n)
    (pos : 209<n) (width : J=(n.size+K+1)/K) (hx : x<2^K)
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
  apply Belt.trace sq exec (enter K S) hk (by omega) even big odd width hx src
  exact fun old => local_step e largeK odd pos room size hx src (fun z => back ⟨old,z⟩)

end BitRace.PowerClass.Stretch.Sparse.Descend.Quick
