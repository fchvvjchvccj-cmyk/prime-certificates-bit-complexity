import RaceRouteMachine

namespace BitRace.PlusTrace.Route

open Replay EF.Criterion.Sweep

variable {K : ℕ} [NeZero K] {S : Type}
variable {M : S → Cmd S} {q : Bool → S} {t : Tree} {x a : Bits}

/-- 只有第一段连续的 1 才能补充配额。B 的每次写入恰对应一次弹出。 -/
theorem lead (hk : 2 ≤ K) (v : ℕ)
    (h : Runs M (q (decide (x.length ≤ v + 3*ones x))) [] (x.reverse ++ a) [] t) :
    Runs (table (K := K) M q) (.inl (.lead (idx K v))) x a (List.replicate (v/K) true)
      (timed (2*x.length + (2*((v+2*ones x)/K)-v/K)+2) t) := by
  induction x generalizing v a with
  | nil =>
    simp [ones] at h
    simp only [ones,mul_zero,add_zero,List.length_nil,zero_add]
    rw [show 2*(v/K)-v/K=v/K by omega,timed_succ]
    exact .read rfl (drain _ h)
  | cons u xs ih =>
    cases u with
    | false =>
      simp only [ones,mul_zero,add_zero] at h ⊢
      rw [show 2*(v/K)-v/K=v/K by omega]
      have hh := rest (K := K) (x := false :: xs) (a := a) (q := q) v h
      rw [timed_succ] at hh ⊢
      cases hh with
      | read hread htail =>
        simp only [table,Cmd.read.injEq] at hread
        subst_vars
        exact .read rfl htail
      | putA h _ | getA h _ | putB h _ | getB h _ => simp [table] at h
    | true =>
      have hn := ih (v+2) (a := true::a) (by
        have hif : xs.length ≤ v+2+3*ones xs ↔
            (true::xs).length ≤ v+3*ones (true::xs) := by rw [List.length_cons,ones];omega
        simpa [hif] using h)
      have hi : idx K (v+2) = idx K (v%K+2) := by
        apply Fin.ext
        simp only [idx,Nat.mod_add_mod]
      rw [hi] at hn
      have ht := Nat.div_le_div_right (show v+2 ≤ v+2+2*ones xs by omega) (c := K)
      have ha := Nat.mod_add_div v K
      have hm := Nat.mod_lt v (NeZero.pos K)
      have hz := NeZero.pos K
      rw [ones,List.length_cons,show v+2*(ones xs+1)=v+2+2*ones xs by omega,
        show 2*(xs.length+1)+(2*((v+2+2*ones xs)/K)-v/K)+2 =
          2*xs.length+(2*((v+2+2*ones xs)/K)-v/K)+2+1+1 by omega,
        timed_succ,timed_succ]
      apply Runs.read rfl
      refine Runs.putA (K := table (K := K) M q) (s := .inl (.add (idx K v))) rfl ?_
      change Runs (table (K := K) M q)
        (if v%K+2 < K then .inl (.lead (idx K (v%K+2))) else .inl (.mark (idx K (v%K+2))))
        xs (true::a) _ _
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
        rw [show 2*xs.length+(2*((v+2+2*ones xs)/K)-v/K)+2 =
            2*xs.length+(2*((v+2+2*ones xs)/K)-(v/K+1))+2+1 by omega,timed_succ]
        exact .putB rfl hn

theorem run (hk : 2 ≤ K) (h : Runs M (q (usePlus x)) [] x.reverse [] t) :
    Runs (table (K := K) M q) (.inl (.lead (idx K 0))) x [] [] (timed (cost K x) t) := by
  simpa [cost] using lead (M := M) (q := q) (x := x) (a := []) (t := t) hk 0
    (by simpa [usePlus] using h)

end BitRace.PlusTrace.Route
