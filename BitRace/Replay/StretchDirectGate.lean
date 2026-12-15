import BitRace.Replay.StretchNativeFrame

/-! One actual two-stack program, without an assumption of any external
batch executor, loaded convolution vector, square driver or oracle. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door
open Wheel Replay Nineteen

variable {J K n x : ℕ} {S : Type} {w a b : Bits} {C : S → Cmd S} {s : S}

abbrev Addr (K : ℕ) (S : Type) := Fast.PC K ⊕ (Unit ⊕ S)

def start (K : ℕ) (S : Type) : Addr K S := .inl (Fast.begin K)

def code (u : Wire K) (C : S → Cmd S) (s : S) : Addr K S → Cmd (Addr K S) :=
  Fast.program (kit u) u (Tunnel.send (fun _ => s) false) (Tunnel.tail C)

theorem finite (K : ℕ) [Fintype S] : Nonempty (Fintype (Addr K S)) :=
  ⟨inferInstance⟩

theorem run [NeZero n] (u : Wire K) (hk : 8≤K) (odd : Odd n)
    (large : 209<n) (width : J=(n.size+K+1)/K) (stored : x<2^K)
    {yes : Bool} {t : ℕ}
    (rest : Fast.fails K J n=false → Runs C s w (stack (ready u J n x) a) b
      (timed t (.halt yes))) :
    Runs (code u C s) (start K S) w (stack (ready u J n x) a) b
      (timed (Quick.cost K J n t) (.halt (Quick.answer K J n yes))) := by
  have hk0 : 0<K := by omega
  have size := (stream_time J n hk0 odd.pos width).1
  have room := (Burden.padding hk0 width).2
  have finish : Runs (Tunnel.tail C)
      (Tunnel.send (fun _ => s) false (Fast.fails K J n)) w (stack (ready u J n x) a) b
      (timed (if Fast.fails K J n then 0 else t) (.halt (Quick.answer K J n yes))) := by
    cases hit : Fast.fails K J n with
    | true =>
      rw [Tunnel.send,ite_eq_left rfl,ite_eq_left rfl,Quick.answer,Quick.signal,ite_eq_left hit]
      exact .halt rfl
    | false =>
      rw [Tunnel.send,ite_eq_right (by decide : ¬false=true),ite_eq_right (by decide : ¬false=true),
        Quick.answer,Quick.signal,ite_eq_right (by simp [hit])]
      exact relocate (L:=Tunnel.tail C) Sum.inr (fun _ => rfl) (rest hit)
  rw [←format] at finish ⊢
  rw [Quick.cost,Quick.signal,timed_add]
  exact Fast.raw (go:=Tunnel.send (fun _ => s) false) (C:=Tunnel.tail C) u hk odd large
    room size stored (access u J n x) finish

end BitRace.PowerClass.Stretch.Sparse.Descend.Door
