import BitRace.Replay.BothSides

/-! 双向前端只新增首两位与连续同位的有限控制。
    余量耗尽和清栈直接复用原后继分流程序。 -/

namespace BitRace.Replay.Mirror

open EF.Criterion.Sweep PlusTrace.Route

inductive Phase (K : ℕ) where
  | start
  | first
  | hold (x : Bool)
  | second
  | set (d : Bool)
  | lead (d : Bool) (i : Fin K)
  | add (d : Bool) (i : Fin K)
  | mark (d : Bool) (i : Fin K)
  deriving Fintype

variable {K : ℕ} [NeZero K] {S : Type}

abbrev Control (K : ℕ) (S : Type) := Phase K ⊕ (State K ⊕ S)

def includeCmd {X : Type} : Cmd X → Cmd (Phase K ⊕ X)
  | .halt b => .halt b
  | .read j => .read (fun v => .inr (j v))
  | .toss j => .toss (fun v => .inr (j v))
  | .putA v q => .putA v (.inr q)
  | .getA j => .getA (fun v => .inr (j v))
  | .putB v q => .putB v (.inr q)
  | .getB j => .getB (fun v => .inr (j v))

def panel (M : S → Cmd S) (q : Bool → S) : Control K S → Cmd (Control K S)
  | .inr s => includeCmd (table M q s)
  | .inl .start => .toss (fun _ => .inl .first)
  | .inl .first => .read (fun
      | none => .inr (.inl .drain)
      | some a => .inl (.hold a))
  | .inl (.hold x) => .putA x (.inl .second)
  | .inl .second => .read (fun
      | none => .inr (.inl .drain)
      | some d => .inl (.set d))
  | .inl (.set d) => .putA d (.inl (.lead d (idx K 4)))
  | .inl (.lead d i) => .read (fun
      | none => .inr (.inl .drain)
      | some a => if a = d then .inl (.add d i) else .inr (.inl (.save i a)))
  | .inl (.add d i) => .putA d
      (if i.val+2 < K then .inl (.lead d (idx K (i.val+2))) else .inl (.mark d (idx K (i.val+2))))
  | .inl (.mark d i) => .putB true (.inl (.lead d i))

variable {M : S → Cmd S} {q : Bool → S} {t : Tree} {x a b : Bits}

theorem reuse {s : State K ⊕ S} (h : Runs (table M q) s x a b t) :
    Runs (panel (K := K) M q) (.inr s) x a b t := by
  induction h with
  | halt h => exact .halt (by rw [panel,h];rfl)
  | read h _ ih => exact .read (by rw [panel,h];rfl) ih
  | toss h _ _ l r => exact .toss (by rw [panel,h];rfl) l r
  | putA h _ ih => exact .putA (by rw [panel,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [panel,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [panel,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [panel,h];rfl) ih

theorem leading (hk : 2 ≤ K) (d : Bool) (v : ℕ)
    (h : Runs M (q (decide (x.length ≤ v + 3*streak d x))) [] (x.reverse ++ a) [] t) :
    Runs (panel (K := K) M q) (.inl (.lead d (idx K v))) x a (List.replicate (v/K) true)
      (timed (2*x.length + (2*((v+2*streak d x)/K)-v/K)+2) t) := by
  induction x generalizing v a with
  | nil =>
    simp [streak] at h
    simp only [streak,mul_zero,add_zero,List.length_nil,zero_add]
    rw [show 2*(v/K)-v/K=v/K by omega,timed_succ]
    exact .read rfl (reuse (drain _ h))
  | cons u xs ih =>
    by_cases match' : u = d
    · subst u
      have hn := ih (v+2) (a := d::a) (by
        have hif : xs.length ≤ v+2+3*streak d xs ↔
            (d::xs).length ≤ v+3*streak d (d::xs) := by
          rw [List.length_cons,streak,ite_eq_left rfl];omega
        simpa [hif] using h)
      have hi : idx K (v+2) = idx K (v%K+2) := by
        apply Fin.ext
        simp only [idx,Nat.mod_add_mod]
      rw [hi] at hn
      have ht := Nat.div_le_div_right (show v+2 ≤ v+2+2*streak d xs by omega) (c := K)
      have ha := Nat.mod_add_div v K
      have hm := Nat.mod_lt v (NeZero.pos K)
      have hz := NeZero.pos K
      rw [streak,ite_eq_left rfl,List.length_cons,show v+2*(streak d xs+1)=v+2+2*streak d xs by omega,
        show 2*(xs.length+1)+(2*((v+2+2*streak d xs)/K)-v/K)+2 =
          2*xs.length+(2*((v+2+2*streak d xs)/K)-v/K)+2+1+1 by omega,
        timed_succ,timed_succ]
      apply Runs.read rfl
      simp only [List.head?_cons, List.tail_cons]
      refine Runs.putA (K := panel (K := K) M q) (s := .inl (.add d (idx K v))) rfl ?_
      change Runs (panel (K := K) M q)
        (if v%K+2 < K then .inl (.lead d (idx K (v%K+2))) else .inl (.mark d (idx K (v%K+2))))
        xs (d::a) _ _
      split
      next he =>
        have hd : (v+2)/K = v/K := Nat.div_eq_of_lt_le
          (by rw [mul_comm];omega) (by rw [add_mul,one_mul,mul_comm (v/K)];omega)
        rw [hd] at hn
        exact hn
      next he =>
        have hd : (v+2)/K = v/K+1 := Nat.div_eq_of_lt_le
          (by rw [add_mul,one_mul,mul_comm (v/K)];omega)
          (by rw [add_mul,one_mul,add_mul,one_mul,mul_comm (v/K)];omega)
        rw [hd,List.replicate_succ] at hn
        rw [show 2*xs.length+(2*((v+2+2*streak d xs)/K)-v/K)+2 =
            2*xs.length+(2*((v+2+2*streak d xs)/K)-(v/K+1))+2+1 by omega,timed_succ]
        exact .putB rfl hn
    · simp only [streak,ite_eq_right match',mul_zero,add_zero] at h ⊢
      rw [show 2*(v/K)-v/K=v/K by omega]
      have hh := rest (K := K) (x := u :: xs) (a := a) (q := q) v h
      rw [timed_succ] at hh ⊢
      cases hh with
      | read hread htail =>
        simp only [table,Cmd.read.injEq] at hread
        subst_vars
        apply Runs.read rfl
        simp only [List.head?_cons,List.tail_cons,ite_eq_right match']
        exact reuse htail
      | putA h _ | getA h _ | putB h _ | getB h _ => simp [table] at h

def clock (K : ℕ) (x : Bits) := 2*x.length + 2*(2*span x/K)+2

theorem route (hk : 5 ≤ K) (h : Runs M (q (long x)) [] x.reverse [] t) :
    Runs (panel (K := K) M q) (.inl .first) x [] [] (timed (clock K x) t) := by
  have l₁ : 2/K = 0 := Nat.div_eq_of_lt (by omega)
  have l₂ : 4/K = 0 := Nat.div_eq_of_lt (by omega)
  match x with
  | [] =>
    simp [long,span] at h
    simp only [clock,span,List.length_nil,mul_zero,Nat.zero_div,zero_add,timed_succ]
    exact .read rfl (reuse (drain 0 h))
  | [z] =>
    simp [long,span] at h
    simp only [clock,span,List.length_cons,List.length_nil,mul_one,l₁,mul_zero,add_zero]
    exact .read rfl (.putA rfl (.read rfl (reuse (drain 0 h))))
  | z::d::xs =>
    have hh := leading (K := K) (M := M) (q := q) (t := t) (x := xs) (a := [d,z])
      (by omega) d 4 (by
        have he : xs.length ≤ 4+3*streak d xs ↔ xs.length+1+1 ≤ 3*(streak d xs+2) := by omega
        simpa [long,span,he] using h)
    rw [l₂,List.replicate_zero,Nat.sub_zero] at hh
    rw [clock,span,List.length_cons,List.length_cons,
      show 2*(streak d xs+2) = 4+2*streak d xs by omega,
      show 2*(xs.length+1+1)+2*((4+2*streak d xs)/K)+2 =
        2*xs.length+2*((4+2*streak d xs)/K)+2+1+1+1+1 by omega,
      timed_succ,timed_succ,timed_succ,timed_succ]
    exact .read rfl (.putA rfl (.read rfl (.putA rfl hh)))

end BitRace.Replay.Mirror
