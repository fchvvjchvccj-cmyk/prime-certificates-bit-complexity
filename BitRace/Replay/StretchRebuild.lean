import BitRace.Replay.StretchCarry

/-! No bound on the length of the high zero tail is assumed. Once 4n fits in
J blocks, every extra output row can be consumed and charged without turning
the extra padding into extra Montgomery limbs. -/
namespace BitRace.PowerClass.Stretch.Trim
open Replay

variable {K m u J N n x : ℕ} {D : Format K m u} {cs : List (Column m)} {c : Fin 4}

theorem tail_off (h : Holds D N n cs) (endp : 4*n+c.val=0) (w : Block K) :
    ∀ r ∈ (trans (back D) (c,w) cs).2, r.1 = false := by
  induction h generalizing c w with
  | nil => simp [trans]
  | @cons n N z zs head tail ih =>
    have e : 4*(n/2^K)+(carry (low K n) c).val=0 := by
      rw [carry_eq,endp,Nat.zero_div]
    have inactive : mark (low K n) c = false := by rw [mark_eq,endp,Nat.zero_mod];rfl
    simp only [trans,back,head,List.mem_cons]
    intro r hr
    rcases hr with rfl|hmem
    · exact inactive
    · exact ih e (low K 0) _ hmem

theorem rebuild (h : Holds D N n cs) (fitJ : fit K J n c)
    (lo : 0 < J) (hi : J ≤ N) (hx : x < 2^K) :
    Cut (trans (back D) (c,low K x) cs).2 (frame D J n x) := by
  induction h generalizing J c x with
  | nil => omega
  | @cons n N z zs head tail ih =>
    cases J with
    | zero => omega
    | succ J =>
      rw [trans,back,head,frame]
      have xx : x / 2^K = 0 := Nat.div_eq_of_lt hx
      rw [xx]
      cases J with
      | zero =>
        have one : 0 < 4*n+c.val := by
          simpa only [fit,Nat.sub_self,pow_zero,Nat.one_le_iff_ne_zero,
            Nat.pos_iff_ne_zero] using fitJ.1
        have two : 4*n+c.val < 2^K := by simpa only [Nat.zero_add,pow_one] using fitJ.2
        have active : mark (low K n) c = true := by
          rw [mark_eq,Nat.mod_eq_of_lt two,decide_eq_true one]
        have stop : 4*(n/2^K)+(carry (low K n) c).val=0 := by
          rw [carry_eq,Nat.div_eq_of_lt two]
        refine ⟨[],D.write (low K n) (low K x),_,?_,rfl,tail_off tail stop (low K 0)⟩
        rw [active]
        rfl
      | succ J =>
        exact (ih (x:=0) (next_fit fitJ) (Nat.zero_lt_succ _) (Nat.le_of_succ_le_succ hi)
          (by positivity)).prepend _

theorem restore {S : Type} (h : Holds D N n cs) (hn : 0 < n) (hk : 0 < K)
    (width : J = (n.size+K+1)/K) (hi : J ≤ N) (hx : x < 2^K)
    {P : S → Cmd S} {s : S} {w a b : Bits} {tree : Tree}
    (r : Runs P s w (stack (frame D J n x) a) b tree) :
    Runs (program (back D) (fun _ => s) P) (.inl (.entry (0,low K x))) w
      (stack cs a) b (timed (price m u N J) tree) := by
  have pos : 1 ≤ J := by rw [width]; exact (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have cut := rebuild h (show fit K J n 0 by rw [width];exact bits_fit hk hn) pos hi hx
  have step := execute (back D) (fun _ => s) (q:=(0,low K x)) (P:=P)
    (a:=a) (b:=b) (x:=w) (tree:=tree) cut r
  rwa [h.length,frame_length] at step

end BitRace.PowerClass.Stretch.Trim
