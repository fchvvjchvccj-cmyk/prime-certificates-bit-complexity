import tools.e3.DuoRaw

/-! 把原字的平移检查接到实际到达字。记录一次、两次查符号与是否调用后端。 -/
namespace BitRace.Replay.Composite.DuoStop

open BitRace.PlusTrace
variable {n a x p m i t c M b : ℕ}
open DeepHalf LiveReuse BitRace.Marked.MontGuard
variable {q L y r v : ℕ}
variable {z : Bits}

theorem cop (ho : Odd n) : (radix n).Coprime n := by
  unfold radix
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.pow_left
  exact Nat.coprime_two_left.mpr ho

theorem marked (hm : 2048 ≤ M) (live : Dispatch.reached 16384 M n z) :
    ((screen n (Marked.base z)).1 && Duo.check n (value n z)) = Duo.check n (value n z) ∧
    (screen n (Marked.base z)).2 ≤ 2 := by
  have gt := Nat.lt_size.mp (show 2 < n.size by have := live.1;omega)
  have hn : 2 < n := by omega
  have ho := live.2.1
  have ha : Marked.base z ≡ value n z*radix n [MOD n] := represented ho.pos (cop ho)
  obtain ⟨lo,lt⟩ := ShortOrder.Prefix.Reuse.Sixth.range hm live
  exact ⟨exact_word hn ho lo lt ha,(screen_eq hn ho lo lt ha).2⟩

theorem short (h : Trap n p m) (w : Witness n p M i z) :
    0 < minus n (Marked.base z) ∧ Prefix.symbol n (minus n (Marked.base z)) = 0 ∧
    screen n (Marked.base z) = (false,1) := by
  have ho := h.odd
  have hn : 2 < n := by
    have := Nat.lt_size.mp (show 2 < n.size by have := h.big;omega)
    omega
  have ha : Marked.base z ≡ value n z*radix n [MOD n] := represented ho.pos (cop ho)
  have hit := (signs hn ho ha).1.trans w.first
  have pos : 0 < minus n (Marked.base z) := by
    by_contra! hh
    have eq := (shifted hn ho ha).1
    rw [Nat.eq_zero_of_le_zero hh] at eq
    have ee := Nat.ModEq.cancel_right_of_coprime (cop ho).symm.gcd_eq_one
      (show ((value n z+n-2)%n)*radix n ≡ 0*radix n [MOD n] by rw [zero_mul];exact eq.symm)
    exact w.positive.ne' (ee.eq_of_lt_of_lt (Nat.mod_lt _ ho.pos) ho.pos)
  exact ⟨pos,hit,by simp only [screen,hit,ite_true]⟩

theorem old_failures (hm : 131072 ≤ M) (b : ℕ) (hx : 0 < x) (f : Octant.Target 16384) :
    ∃ n z, b ≤ n.size ∧ ¬ n.Prime ∧ x.Coprime n ∧ Dispatch.reached 16384 M n z ∧
      Octant.pick f n z = true ∧ (value n z).Coprime n ∧
      Frame.Factor.Half.rest n 3 < Frame.Factor.Half.root n 3 ∧
      SingleLate.Miss n (value n z) ∧ Duo.openWord n (value n z) = true ∧
      0 < minus n (Marked.base z) ∧ Prefix.symbol n (minus n (Marked.base z)) = 0 ∧
      screen n (Marked.base z) = (false,1) := by
  obtain ⟨n,p,m,z,sz,u,h,w,chosen,fit,_⟩ := selected hm b hx f
  obtain ⟨pos,hit,stop⟩ := short h w
  have np := integer h.odd pos (Nat.mod_lt _ h.odd.pos) hit
  exact ⟨n,z,sz,np,u,w.late.bad.live,chosen,w.late.unit,fit,w.late.miss,w.old,pos,hit,stop⟩

end BitRace.Replay.Composite.DuoStop
