import BitRace.Replay.MirrorLate
import RaceBandClock

/-! 交叉复验。外部模块来自本地主仓 R0064。
    两个可排除的具体实现甚至不能靠按输入自由二选一解决时限。 -/

namespace BitRace.Replay.Mirror.Cross

open PlusTrace PlusTrace.Band EF.Criterion.Single

variable {n u H s a : ℕ}

theorem agree (n : ℕ) : Mirror.both n = Band.both n :=
  (both_eq n).trans (Band.same n).symm

theorem supply (side : Bool) (n P e : ℕ) :
    Band.keep side n (2^e) P = Band.keep side (n%120) 1 (P%3) := by
  have dv : ¬ 3 ∣ 2^e := by
    intro h
    have := Nat.prime_three.dvd_of_dvd_pow h
    omega
  have ne : ¬ 2^e%3 = 0 := fun h => dv (Nat.dvd_of_mod_eq_zero h)
  simp [Band.keep,ne,Nat.mod_mod_of_dvd n (by decide : 3 ∣ 120)]

/-- 即使 n、二幂、窗口位宽均落在同一固定表项，只看模 120 仍不能决定候选的余数。 -/
theorem need_product :
    61%120 = 181%120 ∧ 61 = 4*15+1 ∧ 181 = 4*45+1 ∧
    15 < (4*2)^2 ∧ 45 < (4*2)^2 ∧
    Band.keep false 61 4 (2*(15/(2*4))) ≠ Band.keep false 181 4 (2*(45/(2*4))) := by
  decide

def quick (n a s u H : ℕ) :=
  if h : 0 < n then
    letI : NeZero n := ⟨h.ne'⟩
    if Minus.sieve n (2^(s+2)) u H then false else decide ((a : ZMod n)^(n/2) = -1)
  else false

theorem quick_iff (hn : n=2^(s+2)*u+1) (ho : Odd u) (hh : 0 < H)
    (hc : u < (2^(s+2)*H)^2) (h4 : n%4=1) (pick : choose (n%120) = some a) :
    quick n a s u H = true ↔ n.Prime := by
  have pos : 0 < n := by omega
  let : NeZero n := ⟨pos.ne'⟩
  rw [quick,dite_eq_left pos]
  split
  next h => simp [show ¬n.Prime from fun hp => Bool.false_ne_true ((Minus.clear hp).symm.trans h)]
  next h =>
    rw [decide_eq_true_eq]
    constructor
    · intro ok
      have half : n/2 = 2^(s+1)*u := by rw [hn,pow_succ',mul_assoc];omega
      rw [half] at ok
      exact Minus.sound hn (Nat.odd_iff.mpr (by omega)) ho hh hc ok (by simpa using h)
    · intro hp
      rw [mod_table] at pick
      rw [← PlusTrace.Prefix.euler hp,choose_neg h4 pick,Int.cast_neg,Int.cast_one]

/-- 每条轨迹可自行选择显式行或逐项窗口，甚至免费决定分支。 -/
theorem either_late {S : Type} {B : Mirror.Backend S} {M : Machines} {K L C : ℕ}
    (replay : Handoff.Replays M (B.tree K))
    (paid : ∀ p u : ℕ, ∀ [Fact p.Prime], L ≤ p.size → p%8 = 3 → p+1 = 4*u → Odd u →
      verdict p = none → long p.bits = false → small p 4 (Band.span 2 u) = false →
      window p 4 u (Band.span 2 u) = false →
      Explicit p (Select.radix p.size 2) (B.W p) ∨ Band.span 2 u - 1 ≤ B.W p) :
    ¬ Handoff.E2 M C := by
  rintro ⟨i,good⟩
  obtain ⟨p,hp,u,pr,h8,_,he,ho,hu,hs,hw⟩ := Band.late (2^(i+L+C+2048))
  let : Fact p.Prime := ⟨pr⟩
  have hb := Nat.lt_size.mpr hp.le
  obtain ⟨none',gate,_,hr,lt⟩ := fallback pr h8 (by omega)
  have slow : CM.V p.size + C < B.W p := by
    rcases paid p u (by omega) h8 he ho none' gate hs hw with row|each
    · exact explicit_slow (by omega) (by omega) hr lt row
    · have up := CM.U_lt_mul_pred (show 65 ≤ p.size by omega)
      have := CM.V_le_U p.size
      rw [Nat.mul_sub,mul_one,← sq] at up
      omega
  have bad := (B.extra (K := K) pr false true).2.1
  have le := good p pr (by omega) [false,true] (by simp [budget];omega)
    ((replay _ _).1.trans bad)
  rw [(replay _ _).2,B.charge,work,ite_eq_left none'] at le
  omega

#print axioms agree
#print axioms supply
#print axioms need_product
#print axioms quick_iff
#print axioms either_late

end BitRace.Replay.Mirror.Cross
