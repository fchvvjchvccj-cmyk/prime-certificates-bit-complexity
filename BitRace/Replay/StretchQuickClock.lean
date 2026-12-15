import BitRace.Replay.StretchQuick

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Quick
open Wheel Replay Exchange Nineteen Fork
variable {S T U : Type} {K J x n : ℕ} {C : S → Cmd S} {go : Bool → S} {w : Bits}

theorem same [NeZero n] (K J : ℕ) :
    live K J n ↔ Blade.live K J n := by
  simp only [live,signal,Fast.fails,Blade.live,Tunnel.live,Bool.or_eq_false_iff,and_assoc]

theorem same_answer [NeZero n] (K J : ℕ) (yes : Bool) :
    result K J n yes=Blade.result K J n yes := by
  unfold result answer signal Fast.fails Blade.result Tunnel.result Tunnel.answer Blade.answer
  cases Tunnel.signal K J n <;> cases Blade.signal K J n <;> rfl

theorem cap_iff [NeZero n] (hk : 16384≤K) (hb : 8*K≤n.size) (width : J=(n.size+K+1)/K)
    (t : ℕ) :
    clock K J n t ≤ 16*n.size^2/25 ↔
      (live K J n → Fast.bill K J n+t ≤ Belt.residual K J n) := by
  rw [clock,Belt.exact_cap hk hb width]
  cases hit : signal K J n with
  | true =>
    have r := Belt.reserve hk hb width
    have bound := bound_debit K J
    have tax := Fast.saved (n:=n) K J
    have cheap : Fast.bill K J n ≤ Belt.residual K J n := by
      unfold Belt.residual Mux.space
      omega
    rw [cost,ite_eq_left hit,add_zero]
    exact iff_of_true (fun _ => cheap) (fun h => by have := h.2;simp [hit] at this)
  | false =>
    rw [cost,ite_eq_right (by simp [hit])]
    exact ⟨fun h p => h p.1,fun h p => h ⟨p,hit⟩⟩

theorem saved_key [NeZero n] (hk : 16384≤K) (hb : 8*K≤n.size) (width : J=(n.size+K+1)/K) :
    clock K J n (Seek.cost K J small+3*nineteen K J+n.size^2/400) ≤ 16*n.size^2/25 := by
  apply (cap_iff hk hb width _).mpr
  intro _
  have r := Belt.reserve hk hb width
  have bound := bound_debit K J
  have tax := Fast.saved (n:=n) K J
  unfold Belt.residual Mux.space
  omega

theorem fast_deadline [NeZero n] (hk : 16384≤K) (hb : 8*K≤n.size) (width : J=(n.size+K+1)/K)
    (h : n%2^K≠1) (t : ℕ) :
    clock K J n t ≤ 16*n.size^2/25 ↔
      (live K J n → Mont.cycle K J+t ≤ Belt.residual K J n) := by
  rw [cap_iff hk hb width,Fast.one_pass h]

end BitRace.PowerClass.Stretch.Sparse.Descend.Quick
