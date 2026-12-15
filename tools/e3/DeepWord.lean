import tools.e3.SingleLate

/-! 同一门禁类准备两个相距 64 的小系数。共同的三幂把它们送入实际标记区间。 -/
namespace BitRace.Replay.Composite.DeepHalf

open LiveReuse BitRace.Marked.MontGuard
variable {n p m v t c i x k b M : ℕ}

structure Pair (n i : ℕ) where
  y : ℕ
  cop : y.Coprime n
  c : ℕ
  lo : 0 < c
  hi : c+64 ≤ 1024
  words : ∀ a, a = c ∨ a = c+64 → ∃ z : Bits,
    z.length = WordScan.width n.size ∧ Marked.base z = a*y ∧ Marked.base z%64/8 = i

theorem pair (hb : 131072 ≤ n.size) (hu : Nat.Coprime 3 n) (hi : i < 8) :
    Nonempty (Pair n i) := by
  let w := WordScan.width n.size
  let T := 2^(w+3)
  have ht : 256 ≤ T := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 8 ≤ w+3 by unfold w WordScan.width;omega)
  let k := Nat.log 3 (T/256)
  let y := 3^k
  have pos : 0 < y := by unfold y;positivity
  have low : 256 ≤ T/y := by
    have h : y ≤ T/256 := Nat.pow_log_le_self 3 (by omega)
    exact (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm];omega)
  have high : T/y < 768 := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < (3:ℕ)) (T/256)
    rw [pow_succ] at h
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    change T/256 < y*3 at h
    omega
  let r := ((8*i+3)*y^31)%64
  let c := 64*(T/y/64+1)+r
  have hr : r < 64 := Nat.mod_lt _ (by decide)
  have hc : T/y < c ∧ c+64 ≤ 1024 ∧ c+64+1 ≤ 2*(T/y) := by unfold c;omega
  have cy : y.Coprime 64 := (by decide : Nat.Coprime 3 64).pow_left _
  have he : y^32 ≡ 1 [MOD 64] := Nat.ModEq.pow_totient cy
  have mr : r*y ≡ 8*i+3 [MOD 64] := by
    have h := (Nat.mod_modEq ((8*i+3)*y^31) 64).mul_right y
    rw [mul_assoc,← pow_succ] at h
    exact h.trans (by simpa only [mul_one] using he.mul_left (8*i+3))
  refine ⟨⟨y,hu.pow_left k,c,by omega,hc.2.1,?_⟩⟩
  intro a ha
  have ma : a ≡ r [MOD 64] := by unfold Nat.ModEq;unfold c at ha;omega
  have left : T < a*y := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have right : a*y < 2*T := by
    have h := Nat.mul_le_mul_right y (by omega : a+1 ≤ 2*(T/y))
    rw [add_mul,one_mul,mul_assoc] at h
    have := Nat.div_mul_le_self T y
    omega
  have hd : a*y%64 = 8*i+3 := Eq.trans ((ma.mul_right y).trans mr) (Nat.mod_eq_of_lt (by omega))
  have eq : T = 2^w*8 := by unfold T;rw [pow_add];rfl
  obtain ⟨z,hz,hy⟩ := encode (a:=a*y/8) (w:=w) (by omega) (by rw [pow_succ];omega)
  have hx : Marked.base z = a*y := by rw [Marked.base,hy];omega
  exact ⟨z,hz,hx,by rw [hx,hd];omega⟩

end BitRace.Replay.Composite.DeepHalf
