import BitRace.EF.Criterion.SingleFast
import BitRace.EF.Criterion.Balanced

/-! 若小素模数 r 连同 r−1 的认证表一起到达，利用共享树对 n mod r 求阶。
    顶幂由 r 的素性保证。去除互素证据、合并乘积和全部叶子幂。 -/

namespace BitRace.EF.Criterion.Single

open UniformPair.Single LargeOrder Shared

def smallOrder (r x : ℕ) : Block → ℕ × ℕ
  | .atom q => if x = 1 then (1,0) else (q,0)
  | .fork L R =>
    if x = 1 then (1,0) else
    let y := Binary.compute r x (mass R)
    let left := smallOrder r y.1 L
    let z := Binary.compute r x left.1
    let right := smallOrder r z.1 R
    (left.1*right.1,y.2+left.2+z.2+right.2)

theorem erase (r x : ℕ) (T : Block) :
    let v := solve r x true T
    v.ok = true ∧ smallOrder r x T = (v.e,v.powers) := by
  induction T generalizing x with
  | atom q => by_cases hx : x = 1 <;> simp [solve,smallOrder,hx,done,leaf]
  | fork L R ih jh =>
    by_cases hx : x = 1
    · simp [solve,smallOrder,hx,done]
    simp only [solve,smallOrder,ite_eq_right hx,(ih _).1,(ih _).2,ite_true,join,(jh _).1,(jh _).2,
      and_self]

variable {n r w : ℕ} {l : List ℕ}

def permitted (n r w : ℕ) (l : List ℕ) : Bool :=
  let x := n%r
  if x = 0 then false else decide (w < (smallOrder r x (plan l)).1)

theorem log_cost (hc : Certified r l) (hr : 2 < r) (x : ℕ) :
    (smallOrder r x (plan l)).2 ≤ 2*(r-1).log2*(l.length.size+1) ∧
      l.length ≤ (r-1).log2 := by
  have hp := planned hc hr
  have hu := upper hp.proven r x true
  rw [hp.value,hc.1] at hu
  rw [(erase r x _).2]
  exact ⟨hu.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hp.height 1)),
    (plan_spec hc hr x).2.2.2.1⟩

theorem actual (hc : Certified r l) (hr : 2 < r) (hp : r.Prime) (hn : 0 < n%r) :
    (smallOrder r (n%r) (plan l)).1 = orderOf (n : ZMod r) := by
  let : Fact r.Prime := ⟨hp⟩
  let x := n%r
  have hx : x < r := Nat.mod_lt _ hp.pos
  have h₀ : (x : ZMod r) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn hx
  have hd := planned hc hr
  have he := hd.value.trans hc.1
  have hs := solve_spec hd.proven hp.one_lt (a := x) hn (k := true) (by
    intro _
    rw [he,← power_one_iff]
    exact ZMod.pow_card_sub_one_eq_one h₀)
  rw [Nat.mod_eq_of_lt hx] at hs
  have ht := hs.2.2 (erase r x _).1
  have hh := tracked hn hx ht (ht.paid hp)
  have ho := order_at_prime hp hh (Nat.pos_of_dvd_of_pos hs.1 (pos hd.proven))
  rw [(erase r _ _).2]
  unfold x at ho
  rw [ZMod.natCast_mod] at ho
  exact ho.symm

theorem permit_iff (hc : Certified r l) (hr : 2 < r) (hp : r.Prime) :
    permitted n r w l = true ↔ r.Coprime n ∧ Long n r w := by
  let : Fact r.Prime := ⟨hp⟩
  rw [permitted,hp.coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero]
  by_cases h : n%r = 0
  · simp [h]
  rw [ite_eq_right h,decide_eq_true_eq,actual hc hr hp (Nat.pos_of_ne_zero h),
    and_iff_right h]
  have hx : (n : ZMod r) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
    exact h
  have ho : 0 < orderOf (n : ZMod r) :=
    Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)) (by omega)
  constructor
  · intro hl i hi hd
    exact (hl.not_ge ((Nat.le_of_dvd (by omega : 0 < i+1)
      (orderOf_dvd_of_pow_eq_one (power_one_iff.mpr hd))).trans hi))
  · intro hh
    by_contra! hs
    exact hh (orderOf (n : ZMod r)-1) (by omega)
      (power_one_iff.mp (by rw [Nat.sub_add_cancel ho,pow_orderOf_eq_one]))

end BitRace.EF.Criterion.Single
