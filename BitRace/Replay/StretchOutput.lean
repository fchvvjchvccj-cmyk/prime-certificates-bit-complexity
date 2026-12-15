import BitRace.Replay.StretchDigits

/-! The two terminal symbols give the exact second marker location J+1.
Both zero- and nonzero-length stream tails are accounted for explicitly. -/
namespace BitRace.PowerClass.Stretch
open Replay

variable {Q I S : Type} {K u m : ℕ} (C : Codec I K u m) (F : Feeder Q I K)

theorem blank_rows (J : ℕ) :
    output C J (fun _ => 0) (fun _ => 0) 0 0 0 = List.replicate J (blank C false) := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [output,down_zero,Nat.zero_div,Nat.zero_div,ih,List.replicate_succ]
    rfl

theorem blank_tail (extra : ℕ) :
    padding (feederMap C F) extra =
      output C (extra+2) (fun _ => 0) (fun _ => 0) 0 0 2 := by
  rw [output,down_zero,Nat.zero_div,Nat.zero_div,output,
    down_zero,Nat.zero_div,Nat.zero_div]
  change blank C false :: blank C true :: List.replicate extra (blank C false) =
    blank C false :: blank C true :: output C extra (fun _ => 0) (fun _ => 0) 0 0 0
  rw [blank_rows]

theorem flagmod (a : Bool) : decide (a.toNat % 2 = 1) = a := by cases a <;> rfl
theorem flagdiv (a : Bool) : a.toNat / 2 = 0 := by cases a <;> rfl

theorem shiftmod (J : ℕ) : decide (2^(J+1) % 2 = 1) = false := by
  rw [pow_succ',Nat.mul_mod_right]
  rfl

theorem shiftdiv (J : ℕ) : 2^(J+1) / 2 = 2^J := by
  rw [pow_succ',Nat.mul_div_cancel_left _ (by decide : 0 < (2:ℕ))]

theorem feed_correct {J n x : ℕ} {cs : List (Column u)} (s : Source C J n x cs)
    (hn : n < (2^K)^J) (q : Q) (first : Bool) (live : first = true → 0 < J)
    (extra : ℕ) :
    (expand (feederMap C F) (first,q) cs).1 = (false,(build F q J n x).1) ∧
    (expand (feederMap C F) (first,q) cs).2 ++ padding (feederMap C F) extra =
      output C (J+(extra+2)) (build F q J n x).2.1 (build F q J n x).2.2
        n first.toNat (2^(J+1)) := by
  induction s generalizing q first with
  | nil n x =>
    rw [pow_zero] at hn
    have e : n = 0 := by omega
    have f : first = false := by cases first <;> simp_all
    subst n
    subst first
    rw [Nat.zero_add]
    exact ⟨rfl,blank_tail C F extra⟩
  | @cons n x J z zs head tail ih =>
    let c := F q (low K n) (low K x)
    have lt : n / 2^K < (2^K)^J := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rwa [pow_succ] at hn
    obtain ⟨a,b⟩ := ih lt c.1 false (by simp)
    have rewriteHead : (feederMap C F).step (first,q) z =
        ((false,c.1),C.write c.2.1 c.2.2 (low K n) first false) := by
      simp only [feederMap,head,c]
    rw [expand,rewriteHead,build,Nat.succ_add,output,flagmod,flagdiv,
      shiftmod,shiftdiv,down_join,down_join]
    simp only [low_join,List.cons_append]
    exact ⟨a,congrArg (List.cons _) b⟩

theorem launch {J n x : ℕ} {cs : List (Column u)}
    (s : Source C J n x cs) (hn : n < (2^K)^J) (hJ : 0 < J)
    {P : S → Cmd S} {w a b : Bits} {tree : Tree} (go : Q → S) (q : Q)
    (r : Runs P (go (build F q J n x).1) w
      (stack (output C (J+(J+2)) (build F q J n x).2.1 (build F q J n x).2.2
        n 1 (2^(J+1))) a) b tree) :
    Runs (machine (feederMap C F) (go ∘ Prod.snd) P) (.inl (.entry (true,q))) w
      (stack cs a) b (timed (price u m J) tree) := by
  obtain ⟨z,t⟩ := feed_correct C F s hn q true (fun _ => hJ) J
  have comp : price u m J = price u m cs.length := by rw [s.length]
  rw [comp]
  apply execute
  rw [s.length,z,t]
  exact r

end BitRace.PowerClass.Stretch
