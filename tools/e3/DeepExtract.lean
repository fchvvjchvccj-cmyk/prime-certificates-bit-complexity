import tools.e3.DeepLive
import BitRace.Replay.HalfBill

/-! 自动提取可能吸收额外的三因子，前置构造的 t 只给出下界。 -/
namespace BitRace.Replay.Composite.DeepHalf

open LiveReuse BitRace.Marked.MontGuard
variable {n p m v t c i x k b M : ℕ}
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
variable {z : Bits}

theorem Trap.large (h : Trap n p m) : 1 < n := by
  have := h.big
  exact Nat.lt_size.mp (by omega : 1 < n.size)

theorem count_exact (eq : n-1=3^k*v) (hv : 0 < v) :
    Half.count n 3 = k + v.factorization 3 := by
  rw [Half.count,eq,Nat.factorization_mul (by positivity) hv.ne',Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_three]

theorem prior (t : ℕ) :
    let n := SingleLate.input t
    Half.count n 3 = 8*t ∧ root n 3 = 3^(4*t) ∧ rest n 3 = 4358144962 := by
  intro n
  have he : n-1=3^(8*t)*4358144962 := by
    unfold n SingleLate.input
    rw [Nat.add_sub_cancel,mul_comm]
  have cnt := count_exact he (by decide)
  rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 4358144962),add_zero] at cnt
  refine ⟨cnt,?_,?_⟩
  · rw [root,cnt,show 8*t/2=4*t by omega]
  · rw [rest,unitPart,cnt,he,Nat.mul_div_cancel_left _ (by positivity),
      show 8*t%2=0 by omega,pow_zero,one_mul]

theorem Trap.fit (h : Trap n p m) : rest n 3 < root n 3 := by
  obtain ⟨t,v,eq,lt⟩ := h.power
  have hn := h.large
  have hv : 0 < v := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,mul_zero] at eq
    omega
  have cnt := count_exact eq hv
  have lo : 3^t ≤ root n 3 := by
    rw [root,cnt]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he := (Half.square Nat.prime_three hn).1
  have comp : (3^t)^2*rest n 3 ≤ (3^t)^2*v := by
    rw [← pow_mul, mul_comm t 2,← eq,he]
    rw [mul_comm 2 t,pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lo _)
  exact (Nat.le_of_mul_le_mul_left comp (by positivity)).trans_lt (lt.trans_le lo)

theorem stages {a : ℕ} (hn : 1 < n) (miss : SingleLate.Miss n a) :
    let T := root n 3
    let v := rest n 3
    let y := (a:ZMod n)^(v*T)
    y ≠ 1 ∧ y^T ≠ 1 ∧
      (∀ j ≤ Half.count n 3/2, y^(3^j) ≠ 1 ∧ y^(3^j) ≠ -1) ∧
      SquarePart.probe n a T v = false := by
  intro T v y
  have eq : n-1=v*T*T := by
    have e : n-1=T^2*v := (Half.square Nat.prime_three hn).1
    rw [e];ring
  have no := (miss (v*T) (by rw [eq];exact dvd_mul_right _ _)).1
  have all := SingleLate.layers (k:=Half.count n 3/2) miss eq
  have last : y^T ≠ 1 := (all _ le_rfl).1
  refine ⟨no,last,all,?_⟩
  unfold SquarePart.probe
  exact decide_eq_false fun e => last e.2

theorem charge (n : ℕ) :
    Half.price 16384 n 3 = (Half.count n 3/(2*span 16384 (3^2))+3) *
      ((20*16384+8)*limbs n.size 16384+4) := by
  unfold Half.price Frame.Factor.bill Sweep.cost Mont.wide
  ring

end BitRace.Replay.Composite.DeepHalf
