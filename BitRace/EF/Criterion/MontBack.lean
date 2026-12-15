import BitRace.EF.Criterion.MontPass

/-! 反向变换从高位到低位工作。利用进入回程时保留的最高进位，
    在原始列上同时完成两次整块右移。 -/

namespace BitRace.EF.Criterion.Mont

open MulDigit Sweep

variable {K x y n t m N : ℕ} {q : State K}

theorem rev_rev {w : ℕ} (c : Column w) : revCol (revCol c) = c := by
  apply Subtype.ext
  exact List.reverse_reverse _

private theorem back_cons (e : Lane K ≃ Column (width K)) (q : State K)
    (l : Lane K) (cs : List (Column (width K))) :
    let v := walk (reverse e) q (flip cs)
    let w := walk (reverse e) q (flip (e l :: cs))
    w.1 = (back v.1 l).1 ∧ flip w.2 = e (back v.1 l).2 :: flip v.2 := by
  have he (g : Rule (State K) (width K)) (s : State K) (u : List (Column (width K)))
      (c : Column (width K)) :
      walk g s (u ++ [c]) =
        let y := walk g s u
        let z := g y.1 c
        (z.1,y.2 ++ [z.2]) := by
    induction u generalizing s with
    | nil => rfl
    | cons a l ih => simp only [List.cons_append, walk, ih]
  have hr (s : State K) : reverse e s (revCol (e l)) =
      ((back s l).1,revCol (e (back s l).2)) := by simp [reverse,rev_rev]
  have hf : flip (e l :: cs) = flip cs ++ [revCol (e l)] := by simp [Sweep.flip]
  dsimp only
  rw [hf, he]
  dsimp only
  rw [hr]
  simp [Sweep.flip,rev_rev]

theorem roll (e : Lane K ≃ Column (width K))
    (hc : digit K q.carry.val = digit K (t / (2^K)^N))
    (hp : q.prior = digit K (x / (2^K)^N)) (y n m : ℕ) :
    let v := walk (reverse e) q (flip (rows e N x y n t m))
    flip v.2 = rows e N (x/2^K) y n (t/2^K) m ∧
      v.1.mark = q.mark ∧ v.1.prior = digit K x ∧ digit K v.1.carry.val = digit K t := by
  induction N generalizing x y n t m with
  | zero =>
    simp only [pow_zero,Nat.div_one] at hc hp
    exact ⟨rfl,rfl,hp,hc⟩
  | succ N ih =>
    rw [pow_succ' (2^K), ← Nat.div_div_eq_div_mul] at hc hp
    obtain ⟨hw,hm,hx,ht⟩ := ih hc hp (y/2^K) (n/2^K) (m/2)
    let cs := rows e N (x/2^K) (y/2^K) (n/2^K) (t/2^K) (m/2)
    let v := walk (reverse e) q (flip cs)
    obtain ⟨h₁,h₂⟩ := back_cons e q (lane K x y n t m) cs
    dsimp only
    rw [rows, h₁, h₂]
    have hp' : v.1.prior = digit K (x/2^K) := hx
    have hc' : digit K v.1.carry.val = digit K (t/2^K) := ht
    have he : (back v.1 (lane K x y n t m)).2 = lane K (x/2^K) y n (t/2^K) m := by
      simp only [back,lane,hp',hc']
    refine ⟨?_,hm,rfl,?_⟩
    · change e (back v.1 _).2 :: flip v.2 = _
      rw [he,rows]
      exact congrArg (_ :: ·) hw
    · apply Fin.ext
      exact Nat.mod_mod _ _

end BitRace.EF.Criterion.Mont
