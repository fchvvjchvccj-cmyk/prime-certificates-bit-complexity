import tools.e3.ReadyProfile
import BitRace.Replay.SignedBoot

/-! E0a 的稀疏进位窗口。强制同一个实际缩放字在整段连续平方中错过正负一。 -/
namespace BitRace.Replay.Composite.CarryTrap

open LiveReuse BitRace.Marked.MontGuard BitRace.ShortOrder.Prefix.Shift

variable {L W n M a d i w : ℕ}

def low (L : ℕ) := 9*L-1
def gap (L : ℕ) := 20*L
def num (L : ℕ) := 2^low L*(2^gap L+1)+1
def fac (L : ℕ) := 2^L+1
def loss (b : ℕ) := 43+13*b.size
def proj (L d : ℕ) := (2^gap L+1)*2^(low L-d-1)

theorem bits (hl : 1 ≤ L) : (num L).size = 29*L := by
  have eq : num L = 2^(29*L-1)+2^low L+1 := by
    rw [num,mul_add,mul_one,← pow_add,show low L+gap L=29*L-1 by unfold low gap;omega]
  rw [eq]
  have lt := Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show low L+1 < 29*L-1 by unfold low;omega)
  rw [pow_succ] at lt
  have h : 2^(29*L) = 2^(29*L-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have pos := Nat.two_pow_pos (low L)
  have hi := Nat.size_le.mpr (show 2^(29*L-1)+2^low L+1 < 2^(29*L) by omega)
  have lo := Nat.lt_size.mpr (show 2^(29*L-1) ≤ 2^(29*L-1)+2^low L+1 by omega)
  omega

theorem odd (hl : 1 ≤ L) : Odd (num L) := by
  have he := Nat.even_iff.mp ((even_two.pow_of_ne_zero
    (show low L ≠ 0 by unfold low;omega)).mul_right (2^gap L+1))
  rw [num,Nat.odd_iff];omega

theorem reduce (hl : 1 ≤ L) (hs : (2:ℕ)^L ≡ 1 [MOD W] ∨ (2:ℕ)^L+1 ≡ 0 [MOD W]) :
    num L ≡ 2^L+1 [MOD W] := by
  have sq : (2:ℕ)^(2*L) ≡ 1 [MOD W] := by
    rw [mul_comm,pow_mul]
    rcases hs with h|h
    · simpa using h.pow 2
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_one,Nat.cast_zero] at h
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,eq_neg_of_add_eq_zero_left h]
    norm_num
  have high : (2:ℕ)^gap L ≡ 1 [MOD W] := by
    rw [show gap L = 2*L*10 by unfold gap;ring,pow_mul]
    simpa using sq.pow 10
  have mid : (2:ℕ)^low L*2 ≡ 2^L [MOD W] := by
    rw [← pow_succ,show low L+1 = 2*L*4+L by unfold low;omega,pow_add,pow_mul]
    simpa using (sq.pow 4).mul_right (2^L)
  exact (((high.add_right 1).mul_left (2^low L)).trans mid).add_right 1

theorem factor (hl : 1 ≤ L) : fac L ∣ num L := by
  have h : (2:ℕ)^L+1 ≡ 0 [MOD fac L] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  exact Nat.modEq_zero_iff_dvd.mp ((reduce hl (.inr h)).trans h)

theorem wheel (hl : 1 ≤ L) (hw : Odd W) (h : W.totient ∣ L) : (num L).Coprime W := by
  have cr := Nat.coprime_two_left.mpr hw
  have hh : (2:ℕ)^L ≡ 1 [MOD W] := by
    obtain ⟨s,hs⟩ := h
    rw [hs,pow_mul];simpa using (Nat.ModEq.pow_totient cr).pow s
  exact ((reduce hl (.inl hh)).trans (hh.add_right 1)).gcd_eq.trans cr

theorem exact_order (hl : 1 ≤ L) : orderOf (2 : ZMod (fac L)) = 2*L := by
  have e : (2:ℕ)^L+1 ≡ 0 [MOD fac L] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_one,Nat.cast_zero,
    Nat.cast_pow,Nat.cast_ofNat] at e
  have hit : (2 : ZMod (fac L))^(2*L) = 1 := by
    rw [mul_comm,pow_mul,eq_neg_of_add_eq_zero_left e];norm_num
  let v := orderOf (2 : ZMod (fac L))
  have dv : v ∣ 2*L := orderOf_dvd_of_pow_eq_one hit
  have pv : 0 < v := Nat.pos_of_dvd_of_pos dv (by omega)
  have big : L < v := by
    by_contra! h
    have he : (2:ℕ)^v ≡ 1 [MOD fac L] := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
      exact pow_orderOf_eq_one _
    have lo := Nat.one_lt_two_pow pv.ne'
    have hi := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have := he.eq_of_lt_of_lt (by unfold fac;omega) (by unfold fac;omega)
    omega
  obtain ⟨s,hs⟩ := dv
  change v = 2*L
  by_cases h : 2 ≤ s
  · have := Nat.mul_le_mul_left v h;omega
  interval_cases s <;> simp_all

theorem fail (hl : 1 ≤ L) (h3 : 3 ∣ L) (ha : a ≡ 2 [MOD fac L]) :
    a^(num L-1)%fac L ≠ 1 := by
  intro good
  have eq : (2:ℕ)^(num L-1) ≡ 1 [MOD fac L] :=
    (ha.symm.pow _).trans (by rw [Nat.ModEq,good,Nat.mod_eq_of_lt
      (by unfold fac;have := Nat.two_pow_pos L;omega : 1 < fac L)])
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at eq
  have dv := orderOf_dvd_of_pow_eq_one eq
  rw [exact_order hl,num,Nat.add_sub_cancel] at dv
  have bad := Nat.prime_three.dvd_mul.mp (h3.trans ((dvd_mul_left _ 2).trans dv))
  rcases bad with h|h
  · exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hh : (2:ℕ)^gap L ≡ 1 [MOD 3] := by
    rw [show gap L = 2*(10*L) by unfold gap;ring,pow_mul]
    simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (10*L)
  exact (show ¬ (2:ℕ) ≡ 0 [MOD 3] by decide)
    ((hh.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr h))

theorem actual (hm : 131072 ≤ M) (hl : M ≤ L) (h3 : 3 ∣ L) :
    ∃ z, Bad M (num L) z ∧ value (num L) z ≡ 2 [MOD fac L] := by
  let n := num L
  have hb : n.size = 29*L := bits (by omega)
  have ho : Odd n := odd (by omega)
  have he : fac L ∣ n := factor (by omega)
  have high : 8190 < fac L := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 13 ≤ L by omega)
    unfold fac;omega
  have hw : 1*fac L ≤ 2^(WordScan.width n.size) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show L+1 ≤ WordScan.width n.size by unfold WordScan.width; omega)
    rw [pow_succ] at this
    have := Nat.two_pow_pos L
    unfold fac;omega
  obtain ⟨y,hy,ht,_,hr⟩ := MarkedCRT.choose (by decide) (ho.of_dvd_nat he)
    (Nat.coprime_one_left _) hw (radix n)
  obtain ⟨z,hz,hzy⟩ := encode hy ht
  have hx : Marked.base z = 8*y+3 := by rw [Marked.base,hzy]
  rw [← hx] at hr
  have cr : (radix n).Coprime n := by
    unfold radix
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr ho
  have ha : Marked.base z ≡ value n z*radix n [MOD n] := represented ho.pos cr
  have live : Dispatch.reached 16384 M n z :=
    ⟨by omega,ho,hz,decide_eq_false (MarkedCRT.escapes he high cr hr ha)⟩
  have hv : value n z ≡ 2 [MOD fac L] :=
    Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.of_dvd_right he cr).symm.gcd_eq_one
      ((ha.of_dvd he).symm.trans hr)
  exact ⟨z,by_factor hm live he (by omega) (fail (by omega) h3 hv),hv⟩

theorem bounds (hl : 131072 ≤ L) (hd : d = loss (num L).size) :
    2*d ≤ L ∧ 3*d+2 ≤ low L ∧ 2*low L ≤ gap L+3*d ∧
    2*gap L+7*d+2 ≤ 5*low L ∧ gap L ≠ 2*low L+2 := by
  have aux (s : ℕ) (h : 16 ≤ s) : 58*(43+13*(s+1)) ≤ 2^s := by
    induction s, h using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ];omega
  rw [bits (by omega),loss] at hd
  let b := 29*L
  have hs : 17 < b.size := Nat.lt_size.mpr (by unfold b;omega)
  have ht := Nat.lt_size.mp (show b.size-1 < b.size by omega)
  have := aux (b.size-1) (by omega)
  unfold low gap
  unfold b at *
  omega

/-- 记录原 rise 实际进入的平方次数，保留提前终止分支。 -/
def squares (x : ZMod n) : ℕ → ℕ
  | 0 => 0
  | s+1 =>
    if x = -1 then 0 else if s = 0 ∨ x = 1 then 0 else squares (x*x) s + 1

theorem full {x : ZMod n} (h : x^(2^(d+1)) ≠ 1) :
    rise x (d+1) = none ∧ squares x (d+1) = d := by
  induction d generalizing x with
  | zero =>
    have no : x ≠ -1 := fun e => h (by rw [e];norm_num)
    simp [rise,squares,no]
  | succ d ih =>
    have no : x ≠ -1 := fun e => h (by rw [e,pow_succ',pow_mul];norm_num)
    have one : x ≠ 1 := fun e => h (by rw [e,one_pow])
    have next := ih (x := x*x) (by rw [← sq,← pow_mul,← pow_succ'];exact h)
    rw [rise,squares]
    simp [no,one,next]

theorem last {z : Bits} (hl : 131072 ≤ L) (hd : d = loss (num L).size)
    (bad : Bad M (num L) z) :
    let x := (value (num L) z : ZMod (num L))^proj L d
    rise x (d+1) = none ∧ squares x (d+1) = d := by
  intro x
  apply full
  have hb := (bounds hl hd).1
  have hn := Nat.lt_size.mp (show 1 < (num L).size by rw [bits (by omega)];omega)
  intro hit
  apply bad.fail
  unfold x proj at hit
  rw [← pow_mul,mul_assoc,← pow_add,show low L-d-1+(d+1) = low L by unfold low;omega,
    mul_comm,show 2^low L*(2^gap L+1) = num L-1 by rw [num,Nat.add_sub_cancel],
    ← Nat.cast_pow,← Nat.cast_one (R := ZMod (num L)),ZMod.natCast_eq_natCast_iff] at hit
  exact Eq.trans hit (Nat.mod_eq_of_lt hn)

theorem family (hm : 131072 ≤ M) (hw : Odd W) (b : ℕ) :
    ∃ L z, M ≤ L ∧ b < (num L).size ∧ (num L).Coprime W ∧ ¬ (num L).Prime ∧
      Bad M (num L) z ∧
      let d := loss (num L).size
      let x := (value (num L) z : ZMod (num L))^proj L d
      rise x (d+1) = none ∧ squares x (d+1) = d := by
  let L := 3*(W.totient*(M+b+1))
  have hi : M+b+1 ≤ L :=
    (Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hw.pos)).trans (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨z,h,_⟩ := actual hm (by omega : M ≤ L) (dvd_mul_right _ _)
  exact ⟨L,z,by omega,by rw [bits (by omega)];omega,
    wheel (by omega) hw ((dvd_mul_right _ _).trans (dvd_mul_left _ _)),
    composite h,h,last (by omega) rfl h⟩

end BitRace.Replay.Composite.CarryTrap
