import BitRace.Replay.RestoreCheck

/-! Unrolled Montgomery instructions. Fixed exponents need no operation
tape. The actual last multiply gives a strict operand-dependent bound. -/
namespace BitRace.Marked.MontGuard
open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit EF.Criterion.Mont Replay

variable {K N n z B y x v : ℕ} {S : Type} {P : S → Cmd S}
    {e : Lane K ≃ Column (width K)} {d : Ext K} {u a b : Bits} {tree : Tree}

def Step (P : S → Cmd S) (e : Lane K ≃ Column (width K)) (d : Ext K)
    (op : Bool) (s t : S) :=
  ∃ (setup : Setup K → S) (bodyPC : Body K → S),
    s = setup (launch K) ∧ Connected P (act (setRule e d op)) setup ∧
    (∀ q, setup (.done q) = bodyPC (body K)) ∧
    Connected P (extend d (Mont.rule e)) bodyPC ∧
    (∀ q : Mont.State K, bodyPC (.done q) = if q.mark then t else bodyPC (body K))

def stepCost (K N : ℕ) := (N+1) * cost (wide K) N

theorem once {s t : S} {op : Bool} (h : Step P e d op s t)
    (hN : 0 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N)
    (hz : z < 2*n) (hr : Represents K N n x v z)
    (hB : B < 2*n) (hb : Represents K N n x 1 B)
    (r : ∀ w, w < 2*n → w < operand op z B + n → Represents K N n x (advance v op) w →
      Runs P t u (stack (sheet e d N 0 (operand op z B) n w 0 B) a) b tree) :
    Runs P s u (stack (sheet e d N 0 y n z 0 B) a) b (timed (stepCost K N) tree) := by
  obtain ⟨setup,pc,rfl,wire,go,linked,stop⟩ := h
  have hv : operand op z B < 2*n := by cases op <;> assumption
  have hn : 0 < n := by omega
  obtain ⟨hl,hc⟩ := redc ho hR hz hv
  have done : Runs P t u (stack (stage e d N z (operand op z B) n B N) a) b tree := by
    rw [stage,Mont.finish _ _ _ (by omega)]
    exact r _ hl (running_lt hn _ _ _ _) (next_rep op ho hr hb hc)
  have hs := series (cs := stage e d N z (operand op z B) n B) (done := State.mark)
    linked stop (staged e d hn hR hz hv B)
    (fun _ _ => sheet_length _ _ _ _ _ _ _ _ _) done hN
  simp only [stage, Mont.frame, pow_zero, Nat.div_one, running, Nat.sub_zero] at hs
  rw [stepCost,add_mul,one_mul,add_comm,timed_add]
  exact align wire go hs

def Path (P : S → Cmd S) (e : Lane K ≃ Column (width K)) (d : Ext K) :
    Bits → S → S → Prop
  | [],s,t => s = t
  | op::rest,s,t => ∃ mid, Step P e d op s mid ∧ Path P e d rest mid t

theorem last_mul {s t : S} {ops : Bits} (h : Path P e d (ops ++ [true]) s t)
    (hN : 0 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N)
    (hz : z < 2*n) (hr : Represents K N n x v z)
    (hB : B < 2*n) (hb : Represents K N n x 1 B)
    (r : ∀ w, w < 2*n → w < B+n → Represents K N n x (exponent v (ops ++ [true])) w →
      Runs P t u (stack (sheet e d N 0 B n w 0 B) a) b tree) :
    Runs P s u (stack (sheet e d N 0 y n z 0 B) a) b
      (timed ((ops.length+1)*stepCost K N) tree) := by
  induction ops generalizing z v y s with
  | nil =>
    simp only [List.nil_append,Path] at h
    obtain ⟨_,h,rfl⟩ := h
    rw [List.length_nil, zero_add, one_mul]
    exact once h hN ho hR hz hr hB hb (fun w wh wl rep => r w wh wl rep)
  | cons op ops ih =>
    rw [List.cons_append, Path] at h
    obtain ⟨mid,first,rest⟩ := h
    rw [List.length_cons,add_mul,one_mul,add_comm (_ * _),timed_add]
    apply once first hN ho hR hz hr hB hb
    intro w wh _ rep
    exact ih rest wh rep r

end BitRace.Marked.MontGuard
