import BitRace.Replay.PeriodMiss
import BitRace.Replay.LonePeriod
import BitRace.Replay.SameCost

/-! 几何和族上所有短字通过同一前筛，小素数成对幂全部取不到。给出原恢复帧和备用判据的接线。 -/

namespace BitRace.Frame.Factor.Half.Period
variable {n b h t q u k r L D : ℕ}

theorem dyadic (pn : 1<n) (lo : 0<h) (form : (2^h-1)*n+1=2^t)
    (small : 3*(h+1)+2 ≤ 2*n.size) : root n 2 ≤ rest n 2 := by
  obtain ⟨u,pos,_,eq⟩ := reduce pn lo form
  have dvd : 2^count n 2 ∣ n-1 := (spec Nat.prime_two pn).1.symm ▸ dvd_mul_right _ (unitPart n 2)
  have ev := dvd_pow_self 2 pos.ne'
  have odd : Odd (2^u-1) := Nat.odd_iff.mpr (by
    have := one_lt_pow₀ (by decide : 1<(2:ℕ)) pos.ne'
    omega)
  have cp := (Nat.coprime_two_left.mpr odd).pow_left (count n 2)
  have dv : 2^count n 2 ∣ 2^h := cp.dvd_of_dvd_mul_right (by
    rw [←eq]
    exact dvd_mul_of_dvd_right dvd _)
  exact small_square Nat.prime_two pn ((Nat.le_of_dvd (by positivity) dv).trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self _))) small

theorem all_small (pn : 1<n) (lo : 0<h) (form : (2^h-1)*n+1=2^t)
    (few : 3*(h+1)+2 ≤ 2*n.size) (hq : q.Prime)
    (small : 3*(q-1+n.size.size)+2 ≤ 2*n.size) : root n q ≤ rest n q := by
  rcases hq.eq_two_or_odd with rfl|odd
  · exact dyadic pn lo form few
  exact misses hq (Nat.odd_iff.mpr odd) pn lo form small

open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Marked.MontGuard
variable {K M : ℕ} {P : Focus.Pattern K 3} {hk : 6 ≤ K} {z : Bits}
  {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K} {S : Type}

theorem live (large : 16384 ≤ K) (hb : 20*K ≤ n.size) (big : M ≤ n.size)
    (hh : 0<h) (few : 20*h≤n.size) (ho : Odd n) (form : (2^h-1)*n+1=2^t)
    (len : z.length=Focus.Sample.width 3 n.size) :
    Focus.live (Focus.set hk P) M (Focus.Sample.width 3) n z := by
  have wide : 3≤z.length := by
    have := (Focus.Sample.logarithm (by omega : 131072 ≤ n.size)).1
    rw [len,Focus.Sample.width,Focus.Sample.amount]
    nlinarith
  refine ⟨big,ho,len,Focus.Isolate.every large hb few hh ho form ?_⟩
  rw [(Focus.set hk P).len _ _ wide,len]

theorem restored (B : Compact e d (Focus.set hk P) M q (Focus.Sample.width 3) S)
    (large : 16384 ≤ K) (hb : 20*K ≤ n.size) (big : M ≤ n.size)
    (hh : 0<h) (few : 20*h≤n.size) (ho : Odd n) (form : (2^h-1)*n+1=2^t)
    (len : z.length=Focus.Sample.width 3 n.size) (hq : q.Prime)
    (small : 3*(q-1+n.size.size)+2 ≤ 2*n.size) :
    let y := Focus.replace P n z
    Runs B.L (B.go false) []
      (stack (Frame.ready e d (limbs n.size K) n (Marked.base y)) []) []
      (TwoTests.ticks (B.steps n y) (B.yes n y)) := by
  have hn : 1<n := by
    by_contra! le
    have := (Nat.size_le_size le).trans Nat.size_one.le
    omega
  have miss := all_small hn hh form (by omega) hq small
  have r := B.run n z (live large hb big hh few ho form len)
  rw [output,nextFrame,ite_eq_right (not_lt.mpr miss),decide_eq_false (not_lt.mpr miss)] at r
  exact r

end BitRace.Frame.Factor.Half.Period
