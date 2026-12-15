import tools.e3.DuoTravel

/-! 第一符号即使返回零，也不保证普通逐轮搬运在时限内。 -/
namespace BitRace.Replay.Composite.DuoStop

open BitRace.PlusTrace
variable {n a x p m i t c M b : ℕ}
open DeepHalf BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Marked.MontGuard
variable {z : Bits} {S : Type} {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)}
  {d : Mont.Ext 16384} {j : ℕ}

def Scans (J : Dispatch.Job e d M S) (n : ℕ) (z : Bits) (j : ℕ) :=
  Crossings J.L n.size J.q
    (stack (Frame.ready e d (limbs n.size 16384) n (Marked.base z)) []) [] j

theorem cost (J : Dispatch.Job e d M S) (live : Dispatch.reached 16384 M n z)
    (path : Scans J n z j) : 2*n.size*j ≤ J.steps n z := by
  obtain ⟨t,r,h⟩ := Crossings.cost path
  have eq := CarryTrap.Clock.unique (J.run n z live) r
  rw [← eq,TwoTests.ticks_time] at h
  omega

theorem too_many (hb : 131072 ≤ b) (hj : 7*b ≤ 16*j+8) (hc : c ≤ b) :
    CM.V b+c+WordScan.width b < 2*b*j := by
  have hi := CM.U_upper b
  have vu := CM.V_le_U b
  have len := WordScan.width_small (by omega : 256 ≤ b)
  have aux := Nat.mul_le_mul_left b hj
  have extra := Nat.mul_lt_mul_of_pos_right (by omega : 100 < b) (by omega : 0 < b)
  have le : WordScan.width b ≤ b := by omega
  nlinarith only [le,extra,hi,vu,hc,aux]

theorem limit (J : Dispatch.Job e d M S) (h : Trap n p m) (w : Witness n p M i z)
    (hc : c ≤ n.size) (path : Scans J n z (count n (Marked.base z))) :
    ¬ J.Remaining n c := by
  have hz := (short h w).2.1
  have rounds := many h.odd w.limited hz
  have pay := cost J w.late.bad.live path
  have obstruction := too_many h.big rounds hc
  intro ok
  have := ok z w.late.bad.live
  omega

theorem no_full_scan (J : Dispatch.Job e d M S) (f : Octant.Target 16384)
    (hm : 131072 ≤ M) (hx : 0 < x) (b c : ℕ)
    (scan : ∀ n z, Dispatch.reached 16384 M n z → Octant.pick f n z = true →
      x.Coprime n → Scans J n z (count n (Marked.base z))) :
    ∃ n z, b ≤ n.size ∧ ¬ n.Prime ∧ x.Coprime n ∧ Dispatch.reached 16384 M n z ∧
      Octant.pick f n z = true ∧ screen n (Marked.base z) = (false,1) ∧
      7*n.size ≤ 16*count n (Marked.base z)+8 ∧ ¬ (J.core le_rfl hm).Deadline n c := by
  obtain ⟨n,p,m,z,sz,u,h,w,pick,_,_⟩ := selected hm (b+c) hx f
  have live := w.late.bad.live
  obtain ⟨_,hz,stop⟩ := short h w
  have no := limit J h w (by omega : c ≤ n.size) (scan n z live pick u)
  exact ⟨n,z,by omega,h.comp,u,live,pick,stop,many h.odd w.limited hz,
    fun ok => no ((J.exact_deadline le_rfl hm live.1 c).mp ok)⟩

end BitRace.Replay.Composite.DuoStop
