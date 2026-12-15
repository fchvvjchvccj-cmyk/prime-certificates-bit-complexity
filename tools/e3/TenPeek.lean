import tools.e3.TenPath

/-! 检查帧终止位，长帧无条件恢复，避免把十列前缀误认成完整输入。 -/
namespace BitRace.Replay.Composite.JetGate.TenFrame.Peek
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power (mapped reroute)
open LucasSweep (Codec ready)
open LucasTrie (Seed)
open LucasCache (span)
variable {K N : ℕ} {S : Type} {u a b : Bits} {tree : Tree}

abbrev Aux (K N : ℕ) (S : Type) := Seed K N ⊕ (Bool × Seed K N) ⊕ Unit ⊕ S
abbrev Addr (K N : ℕ) (S : Type) := LucasTrie.Addr K N (Aux K N S)
def mid (s : Aux K N S) : Addr K N S := .inr (.inr s)
def jump (s : S) : Addr K N S := mid (.inr (.inr (.inr s)))
def start (s : Seed K N) : Addr K N S := mid (.inl s)
def port (q : S) (_ : LucasWatch.Verdict) : Aux K N S := .inr (.inr (.inr q))

noncomputable section
variable (d : Codec K) (q : S) (L : S → Cmd S)

def control : Aux K N S → Cmd (Addr K N S)
  | .inl s => .getA fun o =>
    if o.getD false || keep K N s.2.val s.1.val then mid (.inr (.inl (o.getD false,s)))
    else mid (.inr (.inr (.inl ())))
  | .inr (.inl (v,s)) => .putA v (LucasTrie.emit d (port q) (fun _ => false) (LucasTrie.frame d s).reverse)
  | .inr (.inr (.inl _)) => .halt false
  | .inr (.inr (.inr p)) => mapped jump (L p)

def code : Addr K N S → Cmd (Addr K N S) := LucasTrie.code d start false (port q) (control d q L)
def entry (d : Codec K) : Addr K N S := LucasTrie.load d start []

theorem read (s : Seed K N) (v : Bool)
    (r : Runs L q u (LucasTrie.frame d s ++ v::a) b tree) :
    Runs (code (N:=N) d q L) (entry d) u (LucasTrie.frame d s ++ v::a) b
      (if v || keep K N s.2.val s.1.val then timed (span K N+1+1+span K N) tree
       else timed (span K N+1) (.halt false)) := by
  have step : code (N:=N) d q L (start s) = .getA (fun o =>
      if o.getD false || keep K N s.2.val s.1.val then mid (.inr (.inl (o.getD false,s)))
      else mid (.inr (.inr (.inl ())))) := rfl
  split
  next pos =>
    rw [show span K N+1+1+span K N=span K N+(span K N+1+1) by omega,timed_add]
    apply LucasTrie.read
    rw [timed_succ]
    apply Runs.getA step
    change Runs (code (N:=N) d q L) (if v || keep K N s.2.val s.1.val then
      mid (.inr (.inl (v,s))) else mid (.inr (.inr (.inl ())))) u a b _
    rw [ite_eq_left pos]
    rw [timed_succ]
    have lift := reroute (L:=L) (code (N:=N) d q L) jump (fun _ => rfl) r
    exact .putA rfl (LucasTrie.write d start false (port q) (control d q L) s (fun _ => false) lift)
  next neg =>
    rw [timed_add]
    apply LucasTrie.read
    rw [timed_succ]
    apply Runs.getA step
    change Runs (code (N:=N) d q L) (if v || keep K N s.2.val s.1.val then
      mid (.inr (.inl (v,s))) else mid (.inr (.inr (.inl ())))) u a b _
    rw [ite_eq_right neg]
    exact .halt rfl

end

theorem prefix_exists (d : Codec K) (N i x n : ℕ) :
    ∃ s : Seed K N, ∃ a : Bits,
      stack (ready d (N+i+1) x n) [] = LucasTrie.frame d s ++ true::a := by
  have init (j x n : ℕ) : ∃ y z : ℕ, y < (2^K)^j ∧ z < (2^K)^j ∧ ∃ a : Bits,
      stack (ready d (j+i+1) x n) [] = layout (ready d j y z) ++ true::a := by
    induction j generalizing x n with
    | zero =>
      refine ⟨0,0,by simp,by simp,?_⟩
      rw [zero_add,ready,stack,layout,ready,layout]
      exact ⟨_,rfl⟩
    | succ j ih =>
      obtain ⟨y,z,hy,hz,a,h⟩ := ih (x/2^K) (n/2^K)
      let raise (x y : ℕ) := x%2^K + 2^K*y
      have cap (x y : ℕ) (lt : y < (2^K)^j) : raise x y < (2^K)^(j+1) := by
        have m := Nat.mul_le_mul_left (2^K) (show y+1 ≤ (2^K)^j from lt)
        have := Nat.mod_lt x (show 0 < 2^K by positivity)
        unfold raise;rw [pow_succ'];rw [Nat.mul_succ] at m;omega
      have high (x y : ℕ) : raise x y / 2^K=y := by
        have p : 0 < 2^K := by positivity
        unfold raise
        rw [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt (Nat.mod_lt _ p),zero_add]
      have low (x y : ℕ) : MulDigit.digit K (raise x y)=MulDigit.digit K x := by
        simp [raise,MulDigit.digit]
      refine ⟨_,_,cap x y hy,cap n z hz,a,?_⟩
      rw [Nat.succ_add,ready]
      conv_rhs => rw [ready,high,high,low,low]
      unfold stack at h ⊢
      simp only [layout,List.cons_append,List.append_assoc] at h ⊢
      rw [h]
  obtain ⟨y,z,hy,hz,a,h⟩ := init N x n
  exact ⟨LucasTrie.seed K N y z,a,by rw [LucasTrie.frameSeed d hy hz];exact h⟩

end BitRace.Replay.Composite.JetGate.TenFrame.Peek
