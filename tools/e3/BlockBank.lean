import tools.e3.BlockAuto

/-! 同一张有限控制表覆盖 360 种块长。通过固定块长的逐字费用转移时限。 -/
namespace BitRace.Replay.Composite.Early

open DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
open BitRace.Frame.Watch
variable {A : Type} {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)}
    {d : Mont.Ext 16384} (J : Dispatch.Job e d M A)

abbrev Cabinet (A : Type) :=
  Sweep.PC Tracker (Mont.wide 16384) ⊕ (Unit ⊕ A)

theorem cabinet_finite [Fintype A] :
    Nonempty (Fintype (Cabinet A)) ∧
    Nonempty (Fintype (Sweep.PC (Bool × Tracker) (Mont.wide 16384) ⊕ A)) := by
  classical
  exact ⟨⟨inferInstance⟩,⟨inferInstance⟩⟩

theorem quantity (t : ℕ) : (∑ j : Fin t, (2:ℕ)^j.val)*2^2*256+1 < 2^(t+10) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (2:ℕ)^j),pow_add]
  have eq := geom_sum_mul_add (1:ℕ) t
  norm_num at eq
  omega

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 512 in
/-- 进位和颜色选择器的全部静态状态。未计外层往返控制和原有后继。 -/
theorem tracker_size : Fintype.card Tracker < 2^370 := by
  classical
  unfold Tracker
  rw [Fintype.card_option,Fintype.card_sigma]
  have term (j : Index) : Fintype.card (ObserveState (coef j)) = 2^(j.val+2)*256 := by
    unfold ObserveState Color
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
    unfold coef
    rw [Nat.sub_add_cancel (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))]
    rfl
  simp_rw [term,pow_add]
  rw [← Finset.sum_mul,← Finset.sum_mul]
  exact quantity 360

def bank (hm : 131072 ≤ M) : Dispatch.Job e d M (Cabinet A) where
  L := table (act (plain (track e d))) (fun q => choose J.q (answer q)) (SingleLate.Wheel.back J.L)
  q := .inl (.enter false none)
  yes n z := if auto n then false else J.yes n z
  steps n z := SingleLate.Wheel.toll n + if auto n then 0 else J.steps n z
  run n z live := by
    have hb := hm.trans live.1
    have pos := Nat.lt_size.mp (by omega : 1 < n.size)
    have fit := fits le_rfl (by omega : 8*16384 ≤ n.size)
    unfold SingleLate.Wheel.toll
    rw [← Frame.timed_ticks]
    apply run_auto (choose J.q) (by omega) (by omega : n < (2^16384)^limbs n.size 16384)
    unfold choose
    cases htest : auto n with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      exact SingleLate.Wheel.keep (J.run n z live)
    | true =>
      simp only [ite_true,TwoTests.ticks]
      exact .halt rfl

theorem keeps (hm : 131072 ≤ M) (hp : n.Prime) (hb : M ≤ n.size) :
    (bank J hm).yes n z = J.yes n z ∧
    (bank J hm).steps n z = SingleLate.Wheel.toll n + J.steps n z := by
  let j := first (MulDigit.digit 16384 n)
  exact prime J (range_span j).1 hm ((range_span j).2.2.trans_le hm) hp hb

theorem stops (hm : 131072 ≤ M) (hn : Odd n) (hb : M ≤ n.size)
    (lo : 2 ≤ h) (hi : h ≤ 361) (hit : shape h n) :
    (bank J hm).yes n z = false ∧
    (bank J hm).steps n z = (20*16384+8)*limbs n.size 16384+4 ∧
    (bank J hm).steps n z ≤ 26*n.size ∧
    ((bank J hm).core le_rfl hm).Deadline n 0 := by
  have a := ((auto_iff hn (hm.trans hb)).mpr ⟨h,lo,hi,hit⟩)
  let j := first (MulDigit.digit 16384 n)
  exact caught J (z:=z) (range_span j).1 hm (gate_iff.mp a) hb

theorem survives (M b x : ℕ) (hx : 0 < x) (f : Octant.Target 16384) :
    ∃ h n r z, 361 < h ∧ b < n.size ∧ Liar h r n ∧ x.Coprime n ∧
      Dispatch.reached 16384 M n z ∧ Octant.pick f n z = true ∧ (value n z).Coprime n ∧
      auto n = false := by
  obtain ⟨h,n,r,z,hi,sz,a,cp,live,pick,unit,no⟩ := escapes 361 M b f hx
  have rg := range_span (first (MulDigit.digit 16384 n))
  exact ⟨h,n,r,z,hi,sz,a,cp,live,pick,unit,no _ rg.1 rg.2.1⟩

end BitRace.Replay.Composite.Early
