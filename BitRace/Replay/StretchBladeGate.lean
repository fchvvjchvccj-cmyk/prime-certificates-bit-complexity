import BitRace.Replay.StretchBlade

/-! Splice the partial-hit branch into the old filter. Positive hits
are still not acceptance. Charge the short route exactly, and expose
the sole remaining continuation on survivors. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend.Blade
open Wheel Replay Exchange Nineteen Fork
variable {S T U : Type} {K J x n : ℕ} {C : S → Cmd S} {go : Bool → S} {w : Bits}

theorem cap_iff [NeZero n] (hk : 16384≤K) (hb : 8*K≤n.size) (width : J=(n.size+K+1)/K)
    (t : ℕ) :
    clock K J n t ≤ 16*n.size^2/25 ↔
      (live K J n → debit K J+t ≤ Belt.residual K J n) := by
  rw [clock,Tunnel.cap_iff hk hb width]
  have eq : Fork.bill K J small large+Probe.cost K J small = debit K J := by
    rw [Probe.cost,debit,add_assoc]
  cases hit : signal K J n with
  | true =>
    have r := Belt.reserve hk hb width
    have costBound := bound_debit K J
    have cheap : debit K J ≤ Belt.residual K J n := by
      unfold Belt.residual Mux.space
      omega
    rw [cost,ite_eq_left hit,add_zero,eq]
    exact iff_of_true (fun _ => cheap) (fun h => by have := h.2;simp [hit] at this)
  | false =>
    rw [cost,ite_eq_right (by simp [hit]),← add_assoc,eq]
    exact ⟨fun h p => h p.1,fun h p => h ⟨p,hit⟩⟩

variable {j : Slot} {R : Rail}
    {E : Adapter Slot K (5*K+1) (19*(3*K+1)+K+2)}
    {B : Batch K (19*(3*K+1)+K+2) (5*K+1) (Unit ⊕ Tunnel.Cases K (Cases K S)) T}
    {D : Square (Return K (5*K+1) (Belt.Hub K (Tunnel.Cases K (Cases K S)) T)) U}

theorem integrated [NeZero n] (e : Wire K) (sq : D.RunsOnce R (2^(K/2))) (exec : Executes E B j)
    (hk : 0<K) (largeK : 8≤K) (even : 2 ∣ K) (big : 152<2^K) (odd : Odd n)
    (pos : 1<n) (width : J=(n.size+K+1)/K) (hx : x<2^K)
    (src : Source E.pro J n x (Trim.frame E.raw J n x))
    {t : ℕ} {yes : Bool}
    (back : live K J n →
      Runs C (go (Mux.hasOrbit (Mux.flag K J n))) w (stack (Trim.frame E.raw J n x) []) []
        (timed t (.halt yes))) :
    Runs (roundtrip D (R.codec hk E) (Mux.stage E B (Tunnel.enter K (Cases K S))
      (Tunnel.scene E e (enter K S) (scene E e go C)))
      (.inl (.entry (true,none,Mux.initial)))) (.inl (.next true)) w
        (stack (Trim.frame E.raw J n x) []) []
        (timed (clock K J n t) (.halt (result K J n yes))) := by
  have size := (stream_time J n hk odd.pos width).1
  have room := (Burden.padding hk width).2
  unfold clock result
  apply Tunnel.integrated e sq exec hk (by omega) even big odd pos width hx src
  exact fun old => local_step e largeK odd pos room size hx src (fun z => back ⟨old,z⟩)

theorem reaches [NeZero n] (k : 8≤K) (s i : ℕ) (link : K*(s+1)=10*i+8)
    (hn : n=blind ((2^K)^(s+1))) (digits : J=(n.size+K+1)/K) :
    Tunnel.live K J n ∧ ¬live K J n ∧ ¬n.Prime := by
  obtain ⟨_,_,passed,hit,notp⟩ := new_family (by omega) s i link hn digits
  exact ⟨passed,fun p => Bool.noConfusion (hit.symm.trans p.2),notp⟩

end BitRace.PowerClass.Stretch.Sparse.Descend.Blade
