import BitRace.Replay.StretchInterface

/-! The same finite controller handles a failed feeder and both Boolean
answers from a valid batch. Every exit restores the same input frame. -/
namespace BitRace.PowerClass.Stretch
open Replay

variable {S T I Q : Type} {K u m J n x : ℕ} (A : Adapter I K u m)
  (B : Batch K m u S T) (use : Q → Bool) (go : Q → Bool → S)
  {P : S → Cmd S} {w a b : Bits} {tree : Tree}

theorem gate_run (q : Q) (f g : Vec I) (ans : Bool)
    (hk : 0 < K) (hn : 0 < n) (width : J = (n.size+K+1)/K) (hx : x < 2^K)
    (runs : use q = true → B.Works A.out (J+(J+2)) n
      (output A.pro (J+(J+2)) f g n 1 (2^(J+1))) ans)
    (r : Runs P (go q (if use q then ans else false)) w
      (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs (keyed (store A B go P)) (gate B use (some (low K x),q)) w
      (stack (output A.pro (J+(J+2)) f g n 1 (2^(J+1))) a) b
      (timed ((if use q then batchCost m (J+(J+2)) else 0)+
        Trim.price m u (J+(J+2)) J) tree) := by
  let z : Memo Q K := (some (low K x),q)
  have hi : J ≤ J+(J+2) := Nat.le_add_right _ _
  by_cases hit : use q = true
  · rw [ite_eq_left hit,A.frames] at r
    rw [gate,ite_eq_left hit,ite_eq_left hit,timed_add]
    have batch := runs hit (resumeAt z) (resumeWith A.out go P z) w a b
      (timed (Trim.price m u (J+(J+2)) J) tree)
    have done := batch (fun _ holds => keyed_run
      (L:=fun v => Trim.program (Trim.back A.out) (fun _ => go q v) P)
      (q:=ans) (Trim.restore holds hn hk width hi hx r))
    exact keyed_run (L:=store A B go P) (q:=z)
      (relocate (L:=store A B go P z) Sum.inl (fun _ => rfl) done)
  · rw [ite_eq_right hit] at r
    rw [gate,ite_eq_right hit,ite_eq_right hit,Nat.zero_add]
    have done := Trim.restore (A.loaded (J+(J+2)) f g n 1 (2^(J+1))) hn hk width hi hx r
    exact keyed_run (L:=store A B go P) (q:=z)
      (relocate (L:=store A B go P z) Sum.inr (fun _ => rfl) done)

theorem round (F : Feeder Q I K) (q : Q) (ans : Bool)
    (hk : 0 < K) (hn : 0 < n) (width : J = (n.size+K+1)/K) (hx : x < 2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x))
    (runs : use (build F q J n x).1 = true → B.Works A.out (J+(J+2)) n
      (output A.pro (J+(J+2)) (build F q J n x).2.1 (build F q J n x).2.2
        n 1 (2^(J+1))) ans)
    (r : Runs P (go (build F q J n x).1
      (if use (build F q J n x).1 then ans else false)) w
      (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs (controller A F B use go P) (.inl (.entry (true,none,q))) w
      (stack (Trim.frame A.raw J n x) a) b
      (timed (charge u m J (use (build F q J n x).1)) tree) := by
  have pos : 0 < J := by
    rw [width]
    exact (Nat.le_div_iff_mul_le hk).mpr (by omega : 1*K ≤ n.size+K+1)
  have fit : n < (2^K)^J := by
    have z := (Trim.bits_fit hk hn).2
    rw [width]
    omega
  rw [controller,charge,timed_add]
  apply launch A.pro (remember F) src fit pos (gate B use) (none,q)
  rw [remember_first F q pos]
  exact gate_run A B use go _ _ _ ans hk hn width hx runs r

end BitRace.PowerClass.Stretch
