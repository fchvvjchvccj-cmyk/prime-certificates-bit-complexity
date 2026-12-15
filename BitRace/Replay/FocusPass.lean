import BitRace.Replay.FocusAlign

/-! 从已整理好的第一次平方开始，四条后续模乘和末次比较仍用原线路。
    送给后继的常驻轨和数值轨均为改写后的字，所有费用完整保留。 -/

namespace BitRace.Focus
open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Marked.MontGuard

variable {K n N x y g : ℕ} {z a b u : Bits} {S : Type} {tree : Tree}
    {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K} {L : S → Cmd S}

variable {go : Bool → S} {next : S → Cmd (Board K ⊕ S)}

theorem first_body (hN : 0<N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x<n)
    (rep : Represents K N n g 1 x)
    (r : ∀ w, w < 2*n → Represents K N n g 2 w →
      Runs (Marked.MontGuard.table e d go next) (beginAt K 1) u
        (stack (sheet e d N 0 x n w 0 x) a) b tree) :
    Runs (Marked.MontGuard.table e d go next) (bodyAt 0 (body K)) u
      (stack (sheet e d N x x n 0 1 x) a) b (timed (N*Sweep.cost (wide K) N) tree) := by
  have hn : 0<n := by omega
  have hz : x<2*n := by omega
  obtain ⟨hl,hc⟩ := redc ho hR hz hz
  let P := Marked.MontGuard.table e d go next
  have linked : Connected P (extend d (Mont.rule e)) (bodyAt 0) := by
    intro t h
    cases t with
    | done w => exact (h w rfl).elim
    | _ => rfl
  have stop (q : Mont.State K) :
      bodyAt (S := S) 0 (.done q) =
        if q.mark then beginAt K 1 else bodyAt 0 (body K) := rfl
  have done : Runs P (beginAt K 1) u (stack (stage e d N x x n x N) a) b tree := by
    rw [stage,Mont.finish _ _ _ (by omega)]
    exact r _ hl (next_rep false ho rep rep hc)
  have hs := series (cs := stage e d N x x n x) (done := State.mark)
    linked stop (staged e d hn hR hz hz x)
    (fun _ _ => sheet_length _ _ _ _ _ _ _ _ _) done hN
  simp only [stage, Mont.frame, pow_zero, Nat.div_one, running, Nat.sub_zero] at hs
  exact hs

theorem from_body (hN : 0<N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x<n)
    (rep : x ≡ g*(2^K)^N [MOD n])
    (r : Runs (Marked.MontGuard.table e d go next) (.inr (go (decide (g^12*x ≡ x [MOD n])))) u
      (stack (sheet e d N 0 0 n x 0 x) a) b tree) :
    Runs (Marked.MontGuard.table e d go next) (bodyAt 0 (body K)) u
      (stack (sheet e d N x x n 0 1 x) a) b
      (timed (N*Sweep.cost (wide K) N+4*stepCost K N+Sweep.cost (wide K) N) tree) := by
  have h1 : Represents K N n g 1 x := by simpa only [Mont.Represents,pow_one] using rep
  have path : Path (Marked.MontGuard.table e d go next) e d
      [true,false,false,true] (beginAt K 1) (finalAt K) :=
    ⟨_,action_step e d go next 1,_,action_step e d go next 2,
      _,action_step e d go next 3,_,action_step e d go next 4,rfl⟩
  rw [add_assoc,timed_add,timed_add]
  apply first_body hN ho hR hx h1
  intro w ht hr
  refine last_mul (ops := [true,false,false]) path hN ho hR ht hr (by omega) h1 ?_
  intro t ht last out
  have h13 : t ≡ g^13*(2^K)^N [MOD n] := out
  have eq := single_match hx last (output_eq rep h13)
  refine compare_run (comparator e d go next) (by omega) (by omega) ?_
  rw [eq]
  exact r

def code (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K) (F : Rewrite K)
    (go : Bool → S) (next : S → Cmd (Board K ⊕ S)) :=
  Frame.Watch.table (act (first e d F)) (fun _ => bodyAt 0 (body K))
    (Marked.MontGuard.table e d go next)

theorem pass (F : Rewrite K) (len : F.need ≤ z.length) (hk : 16384 ≤ K)
    (hb : 8*K ≤ n.size) (ho : Odd n) (hx : Marked.base (F.word n z)<n)
    (r : Runs (Marked.MontGuard.table e d go next)
      (.inr (go (Frame.reject K n (Marked.base (F.word n z))))) u
      (stack (Frame.ready e d (limbs n.size K) n (Marked.base (F.word n z))) a) b tree) :
    Runs (code e d F go next) (.inl (launch K)) u
      (stack (Frame.ready e d (limbs n.size K) n (Marked.base z)) a) b
      (timed (total K (limbs n.size K)) tree) := by
  let N := limbs n.size K
  have rep := represented (x := Marked.base (F.word n z)) (show 0<n by omega)
    (((Nat.coprime_two_right.mpr ho).pow_right K).pow_right N).symm
  have hN : 0<N := lt_of_lt_of_le (by decide : 0<8) (Marked.MontGuard.layout hk hb).1
  have price : total K N = Sweep.cost (wide K) N +
      (N*Sweep.cost (wide K) N+4*stepCost K N+Sweep.cost (wide K) N) := by
    unfold total stepCost
    ring
  rw [price,timed_add]
  exact entry F len hN (from_body hN ho (fits hk hb) hx rep r)

end BitRace.Focus
