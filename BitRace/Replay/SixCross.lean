import BitRace.Replay.SixForce
import RaceCrossMirror

/-! 第五轮联合筛与实际短字的接口。把原来指定底数 2 的充分条件推广到
    任意非零真余数。弱根不提升三部，不匹配任何一根时即可拒绝。 -/

namespace BitRace.ShortOrder.Prefix.Reuse.Sixth

open PlusTrace.Cross Dispatch

variable {n a h j s u K M : ℕ} {z : Bits}

theorem left (hn : 1 < n) (eq : n-1 = 6*h) (dv : 3^j ∣ n-1)
    (strong : slot ((a:ZMod n)^h) = 3 ∨ slot ((a:ZMod n)^h) = 6) :
    LeftRule n (3^j) := by
  have ne : slot ((a:ZMod n)^h) ≠ 0 := by omega
  have root : ((a : ZMod n)^h)^2+(a : ZMod n)^h+1=0 ∨ ((a : ZMod n)^h)^2+1=(a : ZMod n)^h := by
    rcases cases_of_match ne with ⟨c,_⟩|⟨c,_⟩|⟨_,v⟩|⟨_,v⟩
    · omega
    · omega
    · exact .inl v
    · exact .inr v
  exact fun _ hp hd => all_three hn eq dv root hp hd

def crossFrom (n s u j f : ℕ) : Bool :=
  if f = 0 then false
  else if f = 3 ∨ f = 6 then choose n s u (3^j)
  else Free.basic n s u

/-- 只有一层或未提取三因子时，直接走双符号筛，完全不触碰标记底数。 -/
def cross (n a s u j : ℕ) : Bool :=
  if j ≤ 1 then Free.basic n s u
  else crossFrom n s u j (slot ((a : ZMod n)^((n-1)/6)))

theorem cross_iff (hn : n+1=2^(s+2)*u) (h4 : n%4=3) (hu : Odd u)
    (h3 : n%3=1) (dv : 3^j ∣ n-1) (lo : 0 < a) (lt : a < n) :
    cross n a s u j = true ↔ n.Prime := by
  have eq : n-1 = 6*((n-1)/6) := by omega
  unfold cross
  split
  · exact Free.basic_iff hn h4 hu h3
  unfold crossFrom
  split
  next bad =>
    exact iff_of_false (by decide) (fun hp => match_prime hp eq lo lt bad)
  split
  next strong =>
    exact choose_iff hn h4 hu (show Odd (3^j) from (show Odd (3:ℕ) by decide).pow)
      dv (left (by omega) eq dv strong)
  next => exact Free.basic_iff hn h4 hu h3

theorem cross_ready (hm : 2048 ≤ M) (live : reached K M n z)
    (hn : n+1=2^(s+2)*u) (h4 : n%4=3) (hu : Odd u) (h3 : n%3=1)
    (dv : 3^j ∣ n-1) :
    cross n (current K n z) s u j = true ↔ n.Prime :=
  cross_iff hn h4 hu h3 dv (range hm live).1 (range hm live).2

/-- 后继二部只有 4 且不取高三部时，执行式中不出现 Lucas 迹或前驱幂。 -/
theorem no_power (h4 : n%4=3) (hj : j ≤ 1) :
    cross n a 0 u j = !Free.sieve n 4 u (width 2 u 3) := by
  have hn : 0 < n := by omega
  simp [cross,hj,Free.basic,hn]

end BitRace.ShortOrder.Prefix.Reuse.Sixth
