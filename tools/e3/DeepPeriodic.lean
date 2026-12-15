import tools.e3.DeepClock

/-! 若额外预筛只读模数的固定余数和三位门禁类，保留全部大素数的一个选中字已足够。 -/
namespace BitRace.Replay.Composite.DeepHalf

open LiveReuse BitRace.Marked.MontGuard
variable {n p m v t c i x k b M : ℕ}
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
variable {z : Bits}

def slot (z : Bits) := Marked.base z%64/8

theorem same_slot {f : Octant.Target 16384} (h : Octant.pick f n z = true) :
    slot z = target f n := by
  have e := congrArg Fin.val (of_decide_eq_true h)
  change OrderSample.base z%8 = target f n at e
  rw [slot,Marked.base]
  omega

theorem same_target {q : ℕ} (f : Octant.Target 16384) (eq : n ≡ q [MOD 2^16384]) :
    target f n = target f q := by
  have e : MulDigit.digit 16384 n = MulDigit.digit 16384 q := Fin.ext eq
  rw [target,target,e]

/-- p 是素数侧只用一次的比较对象。到达字和运算费用一律取自合数 n。 -/
theorem periodic (hm : 131072 ≤ M) (b : ℕ) (hx : 0 < x) (f : Octant.Target 16384)
    (pass : ℕ → ℕ → Bool)
    (grants : ∀ q : ℕ, q.Prime → M ≤ q.size →
      ∃ u, Octant.pick f q u = true ∧ pass (q%x) (slot u) = true) :
    ∃ n p m z, b ≤ n.size ∧ x.Coprime n ∧ Trap n p m ∧ Late M n (target f n) z ∧
      Octant.pick f n z = true ∧ pass (n%x) (slot z) = true := by
  let w := x*2^16384
  have hw : 0 < w := Nat.mul_pos hx (pow_pos (by decide) _)
  obtain ⟨q,hq,gt,eq⟩ := Nat.exists_prime_gt_modEq_one (2^M) hw.ne'
  obtain ⟨u,hit,good⟩ := grants q hq (Nat.lt_size.mpr gt.le).le
  obtain ⟨n,p,m,z,sz,unit,res,h,late,chosen⟩ := selected hm b hw f
  have hn : 1 ≤ n := h.large.le
  have matchN : n ≡ q [MOD w] := ((Nat.modEq_iff_dvd' hn).mpr res).symm.trans eq.symm
  have hx' : x ∣ w := dvd_mul_right _ _
  have r : n%x = q%x := matchN.of_dvd hx'
  have e : slot z = slot u := by
    rw [same_slot chosen,same_slot hit,same_target f (matchN.of_dvd (dvd_mul_left _ _))]
  exact ⟨n,p,m,z,sz,Nat.Coprime.of_dvd_left hx' unit,h,late,chosen,by rw [r,e];exact good⟩

end BitRace.Replay.Composite.DeepHalf
