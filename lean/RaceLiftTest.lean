import RaceLiftGrid

/-! 弱根保留旧窗口，强根只检查缩小的窗口。
    其他情况直接拒绝。一次短指数结果同时用于两种判定。 -/
namespace BitRace.PlusTrace.Lift
open Band Prefix

variable {n s r w : ℕ}

def plus (n s r w : ℕ) : Bool :=
  if h : 0 < n then
    letI : NeZero n := ⟨h.ne'⟩
    let t := up n (seed (pick n).1) s r w
    let u := 3^(r+1)*w
    if t = 0 then !sieve n (2^(s+2)) u (span (s+2) u)
    else if t^2 = 3 then !sieve n (scale s r) w (width s r w)
    else false
  else false

def minus (n s r w : ℕ) : Bool :=
  if h : 0 < n then
    letI : NeZero n := ⟨h.ne'⟩
    let z := down n (Minus.base n) s r w
    let u := 3^(r+1)*w
    if z = -1 then !Minus.sieve n (2^(s+2)) u (span (s+2) u)
    else if z^2+1 = z then !Minus.sieve n (scale s r) w (width s r w)
    else false
  else false

theorem plus_iff (hn : n+1=scale s r*w) (h4 : n%4=3) (ho : Odd w) :
    plus n s r w = true ↔ n.Prime := by
  have h : 0 < n := by omega
  have he : n+1=2^(s+2)*(3^(r+1)*w) := by rw [hn,scale,mul_assoc]
  have hi := Nat.odd_iff.mpr (show n%2=1 by omega)
  have hu : Odd (3^(r+1)*w) := ((show Odd (3:ℕ) by decide).pow).mul ho
  have hf := scaleInfo s r
  simp only [plus,dite_eq_left h]
  split
  next hg =>
    rw [Bool.not_eq_true']
    refine ⟨fun hs => plusSound (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (by omega : 2 ≤ s+2)) (by rw [pow_succ];exact even_two.mul_left _) he hi hu
      (by unfold span;positivity) (enough _ _) (fun _ hd h₂ hv => ?_) hs,fun hp => clear hp⟩
    exact forces (a := seed (pick n).1) (u := 3^r*w) hd h₂ hv hg
  next hg =>
    split
    next hs =>
      rw [Bool.not_eq_true']
      exact ⟨plusSound hf.1 hf.2 hn hi ho (widthPos _ _ _) (fits _ _ _)
        (fun _ hd h₂ hv => forceUp hd h₂ hv hn hs),fun hp => clear hp⟩
    next hs =>
      have hnp : ¬n.Prime := fun hp => hs ((weakOrUp hp hn h4 rfl).resolve_left hg)
      simp [hnp]

theorem minus_iff (hn : n=scale s r*w+1) (h4 : n%4=1) (ho : Odd w) :
    minus n s r w = true ↔ n.Prime := by
  have h : 0 < n := by omega
  have he : n=2^(s+2)*(3^(r+1)*w)+1 := by rw [hn,scale,mul_assoc]
  have hi := Nat.odd_iff.mpr (show n%2=1 by omega)
  have hu : Odd (3^(r+1)*w) := ((show Odd (3:ℕ) by decide).pow).mul ho
  have hf := scaleInfo s r
  have hw : 0 < w := by obtain ⟨i,hi⟩ := ho;omega
  simp only [minus,dite_eq_left h]
  split
  next hg =>
    rw [Bool.not_eq_true']
    refine ⟨fun hs => minusSound (by positivity) (by rw [pow_succ];exact even_two.mul_left _) he hi hu
      (by unfold span;positivity) (enough _ _) (fun _ hd h₂ hv => ?_) hs,fun hp => Minus.clear hp⟩
    exact Minus.forcesMinus (a := Minus.base n) (u := 3^r*w) hd h₂ hv hg
  next hg =>
    split
    next hs =>
      rw [Bool.not_eq_true']
      exact ⟨minusSound (by omega) hf.2 hn hi ho (widthPos _ _ _) (fits _ _ _)
        (fun _ hd h₂ hv => forceDown hd h₂ hv hn hw hs),fun hp => Minus.clear hp⟩
    next hs =>
      have hnp : ¬n.Prime := fun hp => hs ((weakOrDown hp hn h4).resolve_left hg)
      simp [hnp]

end BitRace.PlusTrace.Lift
