import tools.e3.CarryStrip

/-! 用固定消元常数排除全零字的所有公因子，再按周期提升一个模素因子的拒绝。 -/
namespace BitRace.Replay.Composite.CarryTrap.Escape.Unit

open LiveReuse BitRace.Marked.MontGuard
variable {u j D : ℕ}

def C : ℕ := 79377633425023820346884405473
def input (j : ℕ) := 1512+16384*j
def zeros (u : ℕ) := List.replicate (WordScan.width (f u).size) false

private theorem encoded (w : ℕ) : OrderSample.base (List.replicate w false) = 2^w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [List.replicate_succ,pow_succ]
    change Nat.bit false (OrderSample.base _) = _
    rw [ih];simp [Nat.bit];omega

theorem raw (h : u = input j) : Marked.base (zeros u) = 2^(1705+18432*j)+3 := by
  have width : WordScan.width (f u).size = 1702+18432*j := by
    rw [size (by rw [h,input];omega),WordScan.width,h,input];omega
  rw [zeros,Marked.base,encoded,width,show 1705+18432*j = 3+(1702+18432*j) by omega,
    pow_add _ 3];rfl

/-- 若 y³+2y+1 和原始字同为零，固定整数 C 也为零。 -/
private theorem eliminate (y : ZMod D) (hn : y^3+2*y+1=0)
    (hx : 2^32*y^9 = (3:ZMod D)^8) : (C : ZMod D) = 0 := by
  have hy : y^3 = -2*y-1 := by linear_combination hn
  have red : y^9 = -12*y^2+10*y+7 := by
    rw [show y^9 = (y^3)^3 by ring,hy]
    linear_combination -8*hn
  rw [red] at hx
  unfold C
  rw [Nat.cast_ofNat]
  linear_combination
    -(19203058833616299677505-3947602949981039755264*y+8706862864639543214080*y^2)*hx +
    (-51539607552*8706862864639543214080*y +
      51539607552*3947602949981039755264+42949672960*8706862864639543214080)*hn

theorem divisor (h : u = input j) (hn : D ∣ f u) (hx : D ∣ Marked.base (zeros u)) :
    D ∣ C := by
  rw [← ZMod.natCast_eq_zero_iff,f,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hn
  rw [← ZMod.natCast_eq_zero_iff,raw h,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_ofNat] at hx
  rw [← ZMod.natCast_eq_zero_iff]
  apply eliminate _ hn
  rw [← pow_mul,← pow_add,show 32+u*9=(1705+18432*j)*8 by rw [h,input];omega,
    pow_mul,eq_neg_of_add_eq_zero_left hx]
  ring

set_option maxRecDepth 4096 in
private theorem cop (h : C.totient ∣ j) : (f (input j)).Coprime C := by
  obtain ⟨i,hi⟩ := h
  rw [hi]
  have r : f (input (C.totient*i)) ≡ f 1512 [MOD C] :=
    period (s := 16384*i) (by decide) (by unfold input;ring)
  exact r.gcd_eq.trans (by decide +kernel : (f 1512).Coprime C)

theorem unit (h : C.totient ∣ j) : (Marked.base (zeros (input j))).Coprime (f (input j)) := by
  apply Nat.Coprime.symm
  have r := cop h
  exact Nat.eq_one_of_dvd_coprimes r (Nat.gcd_dvd_left _ _)
    (divisor rfl (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

set_option exponentiation.threshold 20000 in
theorem residue (h : 15160 ∣ j) :
    15161 ∣ f (input j) ∧ value (f (input j)) (zeros (input j)) ≡ 6449 [MOD 15161] := by
  have po : (2:ℕ)^15160 ≡ 1 [MOD 15161] := by decide +kernel
  have per (a k : ℕ) : (2:ℕ)^(a+k*j) ≡ 2^a [MOD 15161] := by
    obtain ⟨i,hi⟩ := h
    rw [hi,mul_left_comm k,pow_add,pow_mul]
    simpa using (po.pow (k*i)).mul_left (2^a)
  have dvd : 15161 ∣ f (input j) := by
    have e : f (input j) ≡ f 1512 [MOD 15161] :=
      (((per 1512 16384).pow 3).add ((per 1512 16384).mul_left 2)).add_right 1
    exact Nat.modEq_zero_iff_dvd.mp (e.trans (by decide +kernel))
  let n := f (input j)
  have hu : 2 ≤ input j := by unfold input;omega
  have ho := odd hu
  have cr : (radix n).Coprime n := by
    unfold radix
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr ho
  have hx : Marked.base (zeros (input j)) ≡ 8268 [MOD 15161] := by
    rw [raw rfl]
    exact ((per 1705 18432).add_right 3).trans (by decide +kernel)
  have hr : radix n ≡ 6786 [MOD 15161] := by
    rw [radix,← pow_mul,show n.size = 3*input j+1 from size hu,limbs,
      show 16384*((3*input j+1+16384+1)/16384) = 16384+49152*j by unfold input;omega]
    exact (per 16384 49152).trans (by decide +kernel)
  have rep : Marked.base (zeros (input j)) ≡ value n (zeros (input j))*radix n [MOD n] :=
    represented ho.pos cr
  refine ⟨dvd,Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.of_dvd_right dvd cr).symm.gcd_eq_one ?_⟩
  exact ((rep.of_dvd dvd).symm.trans hx).trans
    ((show 8268 ≡ 6449*6786 [MOD 15161] by decide).trans (hr.symm.mul_left 6449))

private theorem fails (j : ℕ) : ¬ (6449:ℕ)^(f (input j)-1) ≡ 1 [MOD 15161] := by
  have h : (2:ℕ)^input j ≡ 1 [MOD 5] := by
    rw [show input j = 4*(378+4096*j) by unfold input;ring,pow_mul]
    simpa using (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow (378+4096*j)
  have cop : (f (input j)-1).Coprime 5 := by
    rw [f,Nat.add_sub_cancel]
    exact ((h.pow 3).add (h.mul_left 2)).gcd_eq.trans (by decide)
  have yes : (6449:ℕ)^15160 ≡ 1 [MOD 15161] := by decide +kernel
  have no : ¬ (6449:ℕ)^3032 ≡ 1 [MOD 15161] := by decide +kernel
  intro he
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at he yes no
  apply no
  have dw := orderOf_dvd_of_pow_eq_one he
  have dv := orderOf_dvd_of_pow_eq_one yes
  have cp := cop.of_dvd_left dw
  obtain ⟨a,ha⟩ := cp.dvd_of_dvd_mul_left (show _ ∣ 5*3032 from dv)
  rw [ha,pow_mul,pow_orderOf_eq_one,one_pow]

theorem actual {M : ℕ} (hm : 131072 ≤ M) (hu : M ≤ input j)
    (hj : 15160 ∣ j) (hc : C.totient ∣ j) :
    Semiprime.Late M (f (input j)) (zeros (input j)) := by
  let n := f (input j)
  let z := zeros (input j)
  have hb : n.size = 3*input j+1 := size (by omega)
  have ho : Odd n := odd (by omega)
  obtain ⟨dv,hv⟩ := residue hj
  have cr : (radix n).Coprime n := by
    unfold radix
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr ho
  have ha : Marked.base z ≡ value n z*radix n [MOD n] := represented ho.pos cr
  have raw : (Marked.base z).Coprime n := unit hc
  have cop : (value n z).Coprime n :=
    Nat.Coprime.of_dvd_left (dvd_mul_right _ _)
      (show (value n z*radix n).Coprime n from ha.gcd_eq.symm.trans raw)
  have live : Dispatch.reached 16384 M n z := by
    refine ⟨by omega,ho,by simp [z,zeros,n],decide_eq_false ?_⟩
    intro hit
    have e : value n z^12 ≡ 1 [MOD n] :=
      Nat.ModEq.cancel_right_of_coprime raw.symm.gcd_eq_one (by rw [one_mul];exact hit)
    exact (show ¬ (6449:ℕ)^12 ≡ 1 [MOD 15161] by decide) ((hv.symm.pow 12).trans (e.of_dvd dv))
  refine ⟨by_factor hm live dv (by decide) ?_,raw,cop⟩
  intro h
  apply fails j
  exact (hv.symm.pow _).trans (by rw [Nat.ModEq];exact h)

private theorem multiple (T t : ℕ) (ht : 0 < T) : ∃ j, t ≤ j ∧ 15160 ∣ j ∧ T ∣ j :=
  ⟨15160*(T*t),(Nat.le_mul_of_pos_left t ht).trans (Nat.le_mul_of_pos_left _ (by decide)),
    dvd_mul_right _ _,(dvd_mul_right _ _).trans (dvd_mul_left _ _)⟩

theorem family {M : ℕ} (hm : 131072 ≤ M) (b : ℕ) :
    ∃ u, M ≤ u ∧ b < (f u).size ∧ ¬ (f u).Prime ∧ gate (u+1) (2*u-1) = false ∧
      BitRace.PlusTrace.Strip.sieve (2^(u+1)) (f u) = false ∧
      Semiprime.Late M (f u) (zeros u) ∧
      let k := loss (f u).size
      let y := (value (f u) (zeros u) : ZMod (f u))^exponent u k
      BitRace.ShortOrder.Prefix.Shift.rise y (k+1) = none ∧
        902 ≤ squares y (k+1) ∧ 902 ≤ u-k := by
  let t := M+b+2^66
  obtain ⟨j,hi,dv,dc⟩ := multiple C.totient t (Nat.totient_pos.mpr (by decide : 0 < C))
  have hu : M+b+2^66 ≤ input j := by unfold input;exact hi.trans (by omega)
  have h := actual hm (by omega : M ≤ input j) dv dc
  have hb := size (by omega : 2 ≤ input j)
  have high : 66 < (f (input j)).size.size := Nat.lt_size.mpr (by omega)
  have room := (window (show 131072 ≤ input j by omega) rfl).1
  obtain ⟨r,s⟩ := runs_out (by omega) rfl h.1
  refine ⟨input j,by omega,by omega,composite h.1,bypass (by omega)
    (by rw [Nat.even_iff,input];omega),strip_miss (by omega),h,r,?_,by omega⟩
  rw [s,loss];omega

end BitRace.Replay.Composite.CarryTrap.Escape.Unit
