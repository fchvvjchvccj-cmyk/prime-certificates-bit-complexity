import BitRace.Replay.TowerReset

/-! 一张固定控制表反复调用短乘法。每完成一次 x(x+c)，在 B 留一位，供后继恢复指数。 -/

namespace BitRace.Tower
open EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Frame.Factor.Half

variable {K N x y z t i m c s L : ℕ} {e : Lane K ≃ Column (width K)}

abbrev First (K : ℕ) := PC (Control K × Scan) (width K)
abbrev Last (K : ℕ) := PC (Reset K) (width K)
abbrev Board (K : ℕ) (S : Type) := First K ⊕ Last K ⊕ Option Bool ⊕ S

variable {S : Type} (e : Lane K ≃ Column (width K)) (c : ℕ) (go : Bool → S) (P : S → Cmd S)
  {u a b : Bits} {tree : Tree}

def again (K : ℕ) : First K := .enter false (initial K)

def finish (K c : ℕ) : Last K := .enter false (seed K c)

def toFirst (c : ℕ) : First K → Board K S
  | .done w => if w.2.2 then .inr (.inl (finish K c)) else .inl (again K)
  | r => .inl r

def toLast : Last K → Board K S
  | .done w => .inr (.inr (.inl (if w.2.2.1 then none else some (!w.2.2.2))))
  | r => .inr (.inl r)

def next (go : Bool → S) : Option Bool → Board K S
  | none => .inl (again K)
  | some ok => .inr (.inr (.inr (go ok)))

def code : Board K S → Cmd (Board K S)
  | .inl r => command (sweep e) (toFirst c) r
  | .inr (.inl r) => command (act (rebuild e)) toLast r
  | .inr (.inr (.inl v)) => .putB true (next go v)
  | .inr (.inr (.inr q)) => Frame.Watch.lift (Frame.Watch.lift (Frame.Watch.lift (P q)))

theorem first_link : Connected (code e c go P) (sweep e) (toFirst c) := by
  intro r h
  cases r with
  | done v => exact (h v rfl).elim
  | _ => rfl

theorem last_link : Connected (code e c go P) (act (rebuild e)) toLast := by
  intro r h
  cases r with
  | done v => exact (h v rfl).elim
  | _ => rfl

theorem resume {q : S} (r : Runs P q u a b tree) :
    Runs (code e c go P) (.inr (.inr (.inr q))) u a b tree := by
  induction r with
  | halt h => exact .halt (by rw [code,h];rfl)
  | read h _ ih => exact .read (by rw [code,h];rfl) ih
  | toss h _ _ ih il => exact .toss (by rw [code,h];rfl) ih il
  | putA h _ ih => exact .putA (by rw [code,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [code,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [code,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [code,h];rfl) ih

def verdict (t z : ℕ) : Option Bool := if t<z then none else some (decide (t=z))

def price (K N x : ℕ) := (digits K x+1)*cost (width K) N + 1

theorem step (hk : 0<K) (hx : 0<x) (hc : c<2^K)
    (fit : x*(x+c)<(2^K)^N) (hz : z<(2^K)^N)
    (r : Runs (code e c go P) (next go (verdict (x*(x+c)) z)) u
      (stack (frame e N (x*(x+c)) (x*(x+c)+c) z 0) a) (true::b) tree) :
    Runs (code e c go P) (.inl (again K)) u (stack (frame e N x (x+c) z 0) a) b
      (timed (price K N x) tree) := by
  have sm := (Nat.le_mul_of_pos_right x (by omega : 0<x+c)).trans_lt fit
  obtain ⟨lo,up,stop,criterion⟩ := limits hk hx sm
  rw [price,Nat.succ_mul,add_assoc,timed_add]
  refine series (ι:=toFirst c) (N:=N) (cs:=frame e N x (x+c) z) (i:=0) (L:=digits K x)
    (exit:=.inr (.inl (finish K c))) (q:=initial K) (done:=fun w => w.2.2)
    (first_link e c go P) (fun _ => rfl) ?_ (fun _ _ => length_rows ..) ?_ lo
  · intro j hj
    obtain ⟨v,h⟩ := turn e (x+c) z sm (hj.trans_le up)
    exact ⟨v,h.trans (criterion j hj)⟩
  · rw [timed_add,frame,Nat.mod_eq_of_lt stop]
    generalize (2^K)^digits K x*(x+c)=y
    generalize 2^digits K x=m
    rw [← congrArg (cost (width K)) (length_rows e N x y z (x*(x+c)) m)]
    apply both_runs (last_link e c go P) (q:=seed K c)
    obtain ⟨out,flags⟩ := reset e x y m hc fit hz
    simp only [toLast,out,flags,decide_eq_true_eq]
    have eq : (if x*(x+c)<z then none else some (!decide (z<x*(x+c)))) =
        verdict (x*(x+c)) z := by
      unfold verdict
      split
      · rfl
      · congr 1
        apply Bool.eq_iff_iff.mpr
        simp;omega
    rw [eq,timed_succ]
    exact .putB rfl r

end BitRace.Tower
