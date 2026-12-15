import tools.e3.DeepRoute

/-! 在同一个合数和同一条已选中的字上核算两端。守卫只付一次。 -/
namespace BitRace.Replay.Composite.DeepHalf

open LiveReuse BitRace.Marked.MontGuard
variable {n p m v t c i x k b M : ℕ}
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
variable {z : Bits}
open SingleLate.Wheel
variable {S : Type} {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)}
  {f : Octant.Target 16384} {hk : 6 ≤ 16384}
  (B : Backend e (Octant.codec e hk f) M 3 S)
variable {tree : Tree} {j : ℕ}

theorem upfront (h : Trap n p m) :
    512*(Half.price 16384 n 3+8) ≤ n.size^2 ∧ toll n ≤ 26*n.size :=
  ⟨Half.bound le_rfl h.big Nat.prime_three (by decide) h.large,Frame.Watch.linear le_rfl h.big⟩

theorem prices (h : Trap n p m) (late : Late M n (target f n) z)
    (path : HalfPath B n z tree j) :
    (rest n 3*root n 3 < 2^(j+1) → 23*n.size^2 ≤ B.steps n z) ∧
    (root n 3 < 2^(j+1) → 15*n.size^2 ≤ B.steps n z) := by
  have eq := (Half.square Nat.prime_three h.large).1
  have fee := path_time B h late path
  have := tree.time_pos []
  have pay : j*LucasPair.price 16384 (limbs n.size 16384) ≤ B.steps n z := by omega
  exact ⟨fun bits => (SquarePart.Cost.first_bill le_rfl h.big h.large eq bits).trans pay,
    fun bits => (SquarePart.Cost.last_bill le_rfl h.big h.large eq h.fit bits).trans pay⟩

theorem clock [NeZero x] (hm : 131072 ≤ M) (unit : x.Coprime n)
    (h : Trap n p m) (late : Late M n (target f n) z)
    (path : HalfPath B n z tree j) :
    Dispatch.fixed 16384 n.size + (full B x hm).steps n z + 1 =
    Dispatch.fixed 16384 n.size + 8 + toll n + Half.price 16384 n 3 +
      (tree.time [] + j*LucasPair.price 16384 (limbs n.size 16384)) := by
  rw [(actual B hm unit late).2,← path_time B h late path]
  omega

theorem obstruction [NeZero x] (hm : 131072 ≤ M) (unit : x.Coprime n)
    (h : Trap n p m) (late : Late M n (target f n) z)
    (path : HalfPath B n z tree j) (bits : root n 3 < 2^(j+1)) (hc : c ≤ n.size) :
    ¬ (full B x hm).Remaining n c := by
  have paid := (prices B h late path).2 bits
  have high := SquarePart.Cost.strict (K:=16384) (by have := h.big;omega) hc paid
  intro ok
  have fee := ok z late.bad.live
  rw [(actual B hm unit late).2] at fee
  omega

/-- 允许任意固定轮模数、任意由最低块决定的目标、任意固定余量与起算位数。 -/
theorem unbounded [NeZero x] (hm : 131072 ≤ M) (b c : ℕ) (tests : B.Tests)
    (route : ∀ n z, Dispatch.reached 16384 M n z → Octant.pick f n z = true →
      x.Coprime n → rest n 3 < root n 3 → SingleLate.Miss n (value n z) →
      ∃ tree j, HalfPath B n z tree j ∧ root n 3 < 2^(j+1)) :
    ∃ n z, b ≤ n.size ∧ ¬ n.Prime ∧ x.Coprime n ∧ x ∣ n-1 ∧
      Dispatch.reached 16384 M n z ∧ Octant.pick f n z = true ∧
      (full B x hm).yes n z = false ∧
      ¬ ((full B x hm).core le_rfl hm).Deadline n c := by
  obtain ⟨n,p,m,z,sz,unit,res,h,late,chosen⟩ := selected hm (b+c) (NeZero.pos x) f
  obtain ⟨tree,j,path,bits⟩ := route n z late.bad.live chosen unit h.fit late.miss
  have no := obstruction B hm unit h late path bits (by omega : c ≤ n.size)
  exact ⟨n,z,by omega,h.comp,unit,res,late.bad.live,chosen,
    (actual B hm unit late).1.trans (rejects B tests h late),
    fun ok => no (((full B x hm).exact_deadline le_rfl hm late.bad.live.1 c).mp ok)⟩

end BitRace.Replay.Composite.DeepHalf
