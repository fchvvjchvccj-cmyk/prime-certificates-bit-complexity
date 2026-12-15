import tools.e3.SelectedLate

/-! 对应 R0121 的 mark w 3 r i。位数和缩放都可以改变。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing.Interval

open DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
variable {M n p m w i r s x c : ℕ} {z : Bits}

def raw (w r i : ℕ) := 8*(2^3*(2^w+i)+r)+3

theorem candidates (hw : 2 ≤ w) (hr : r < 8) (hu : Nat.Coprime 3 n) :
    ∃ c y : ℕ, 0 < c ∧ c+64 ≤ 1024 ∧ y.Coprime n ∧
      ∀ a, a=c ∨ a=c+64 → ∃ i < 2^w, raw w r i = a*y := by
  let T := 2^(w+6)
  have ht : 256 ≤ T := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 8 ≤ w+6 by omega)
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
  let residue := ((8*r+3)*y^31)%64
  let c := 64*(T/y/64+1)+residue
  have hres : residue < 64 := Nat.mod_lt _ (by decide)
  have hc : T/y < c ∧ c+64 ≤ 1024 ∧ c+64+1 ≤ 2*(T/y) := by unfold c;omega
  have cy : y.Coprime 64 := (by decide : Nat.Coprime 3 64).pow_left _
  have he : y^32 ≡ 1 [MOD 64] := Nat.ModEq.pow_totient cy
  have mr : residue*y ≡ 8*r+3 [MOD 64] := by
    have h := (Nat.mod_modEq ((8*r+3)*y^31) 64).mul_right y
    rw [mul_assoc,← pow_succ] at h
    exact h.trans (by simpa only [mul_one] using he.mul_left (8*r+3))
  refine ⟨c,y,by omega,hc.2.1,hu.pow_left k,?_⟩
  intro a ha
  have ma : a ≡ residue [MOD 64] := by unfold Nat.ModEq;unfold c at ha;omega
  have left : T < a*y := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have right : a*y < 2*T := by
    have h := Nat.mul_le_mul_right y (by omega : a+1 ≤ 2*(T/y))
    rw [add_mul,one_mul,mul_assoc] at h
    have := Nat.div_mul_le_self T y
    omega
  have hd : a*y%64 = 8*r+3 := Eq.trans ((ma.mul_right y).trans mr) (Nat.mod_eq_of_lt (by omega))
  have eq : T=2^w*64 := by unfold T;rw [pow_add];rfl
  refine ⟨a*y/64-2^w,by omega,?_⟩
  unfold raw
  norm_num
  omega

theorem word (h : Trap n p m) (hw : 2 ≤ w) (hr : r < 8) (hs : s.Coprime n) :
    ∃ i < 2^w, let X := raw w r i
               X%64/8 = r ∧ X.Coprime n ∧ (X*s).Coprime n ∧
               ¬ (X*s)^12 ≡ 1 [MOD n] ∧ ¬ (X*s)^(n-1) ≡ 1 [MOD p] ∧
               SingleLate.Miss n (X*s) := by
  obtain ⟨c,y,lo,up,cy,pair⟩ := candidates hw hr h.three
  have choice : ∃ a, (a=c ∨ a=c+64) ∧ ¬ (a*y*s)^(12*m) ≡ 1 [MOD p] := by
    by_contra! all
    have eq := (all c (.inl rfl)).trans (all (c+64) (.inr rfl)).symm
    rw [mul_assoc,mul_assoc (c+64),mul_pow,mul_pow (c+64)] at eq
    have cp := (Nat.Coprime.of_dvd_right h.dv (cy.mul_left hs)).pow_left (12*m)
    have cut := Nat.ModEq.cancel_right_of_coprime cp.symm.gcd_eq_one eq
    have right := (Nat.pow_le_pow_left up (12*m)).trans_lt h.huge
    have hm := h.pos
    have left : c^(12*m) < (c+64)^(12*m) := Nat.pow_lt_pow_left (by omega) (by omega)
    exact left.ne (cut.eq_of_lt_of_lt (left.trans right) right)
  obtain ⟨a,ha,fail⟩ := choice
  obtain ⟨i,lt,eq⟩ := pair a ha
  have unit := (Nat.Coprime.of_dvd_left (h.small a (by omega) (by omega)) h.wheel).mul_left cy
  refine ⟨i,lt,?_,?_⟩
  · unfold raw
    norm_num
    omega
  · rw [eq]
    exact ⟨unit,unit.mul_left hs,h.reduce (unit.mul_left hs) fail⟩

end BitRace.Replay.Composite.DuoStop.Growing.Interval
