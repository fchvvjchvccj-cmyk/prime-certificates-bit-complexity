import tools.e3.MarkedCRT
import BitRace.CompletePrefix
import BitRace.ReuseOrder
import BitRace.Replay.Barriers

/-! 在已标记并缩放的真实字上，给出可达的正负一拒绝及回验拒绝。 -/
namespace BitRace.Replay.Composite.LiveReuse

open BitRace.ShortOrder BitRace.Marked.MontGuard BitRace.EF.Criterion

variable {n d e m q a i : ℕ}

def radix (n : ℕ) := (2^16384)^limbs n.size 16384
def value (n : ℕ) (z : Bits) := decode n (radix n) (Marked.base z)

theorem encode {a w : ℕ} (hl : 2^w ≤ a) (hu : a < 2^(w+1)) :
    ∃ z : Bits, z.length = w ∧ OrderSample.base z = a := by
  induction w generalizing a with
  | zero =>
    have : a = 1 := by norm_num at hl hu; omega
    exact ⟨[],rfl,this.symm⟩
  | succ w ih =>
    rw [pow_succ] at hl hu
    obtain ⟨z,hz,ha⟩ := ih (a := a/2) (by omega) (by omega)
    refine ⟨decide (a%2 = 1)::z,by simp [hz],?_⟩
    unfold OrderSample.base
    rw [StackSaving.prepend]
    change Nat.bit _ (OrderSample.base z) = a
    rw [ha]
    by_cases he : a%2 = 1 <;> simp [he,Nat.bit] <;> omega

structure Bad (m n : ℕ) (z : Bits) : Prop where
  live : Dispatch.reached 16384 m n z
  pos : 0 < value n z
  lt : value n z < n
  fail : (value n z)^(n-1)%n ≠ 1

theorem reach (hm : 131072 ≤ m) (hb : m ≤ n.size) (ho : Odd n)
    (hd : d ∣ n) (he : e ∣ n) (hl : 1 < d) (hu : 8190 < e)
    (hc : d.Coprime e) (hw : d*e ≤ 2^(WordScan.width n.size)) :
    ∃ z, Bad m n z := by
  have hn := ho.pos
  have : NeZero n := ⟨hn.ne'⟩
  have cr : (radix n).Coprime n :=
    by
      unfold radix
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.pow_left
      exact Nat.coprime_two_left.mpr ho
  obtain ⟨y,hy,ht,hx,hr⟩ := MarkedCRT.choose (ho.of_dvd_nat hd) (ho.of_dvd_nat he) hc hw (radix n)
  obtain ⟨z,hz,hzy⟩ := encode hy ht
  have hz' : Marked.base z = 8*y+3 := by rw [Marked.base,hzy]
  rw [← hz'] at hx hr
  have ha : Marked.base z ≡ value n z*radix n [MOD n] := represented hn cr
  have hv := MarkedCRT.escapes he hu cr hr ha
  have ht' := Frame.raw_base (by omega : 2048 ≤ n.size) hz
  refine ⟨z,⟨⟨hb,ho,hz,?_⟩,?_,?_,(MarkedCRT.nonunit hn hd hl cr hx ha (by have := Nat.le_of_dvd hn hd; omega : 0 < n-1)).1⟩⟩
  · exact decide_eq_false hv
  · by_contra! h
    rw [Nat.ModEq,Nat.mod_eq_of_lt ht'.2,show value n z = 0 by omega,zero_mul,Nat.zero_mod] at ha
    exact ht'.1.ne' ha
  · exact ZMod.val_lt _

open Prefix in
theorem trace {z : Bits} (h : Bad m n z) (hm : 131072 ≤ m)
    (hq : 2 ≤ q) (hd : q ∣ n-1) (auth : ℕ → Bool) (tail : List ℕ) :
    Reuse.test auth n (value n z) (q::tail) =
      if q = 2 then ⟨false,[(n-1)/q],[],none⟩
      else if auth q then ⟨false,[(n-1)/q,q],[q],none⟩
      else ⟨false,[(n-1)/q],[q],none⟩ := by
  have hb := h.live.1
  have hn : 1 < n := Nat.lt_size.mp (show 1 < n.size by omega)
  have small : ¬ Long n 1 := by unfold Long; rw [Nat.size_one]; omega
  have high : Long n (n-1) := by
    unfold Long
    have := Binary.pred_size hn
    omega
  have h₃ : ((value n z)^((n-1)/q)%n)^q%n ≠ 1 := by
    rw [← Nat.pow_mod,← pow_mul,Nat.div_mul_cancel hd]
    exact h.fail
  have h₁ : (value n z)^((n-1)/q)%n ≠ 1 := by
    intro he
    rw [he,one_pow,Nat.mod_eq_of_lt hn] at h₃
    contradiction
  have hh : ¬ q ∣ 1 := fun hv => by have := Nat.eq_one_of_dvd_one hv; omega
  rw [Reuse.test,ite_eq_left ⟨h.pos,h.lt⟩,Reuse.scan,
    ite_eq_right (by decide : (1:ℕ) ≠ 0),ite_eq_right small,ite_eq_left high]
  by_cases hq' : q = 2
  · subst q
    have h₂ : (value n z)^((n-1)/2)%n ≠ n-1 := fun he => h₃ (Reuse.square_ok hn he)
    simp [hd,Binary.value,h₁,h₂,Reuse.retain,withPower,reject]
  · cases t : auth q <;>
      simp [hq,hd,hh,Binary.value,h₁,h₃,Reuse.retain,Reuse.confirm,hq',t,withPower,withCheck,reject]

theorem budget (hb : 300 ≤ n.size) (ho : Odd n) {v : List ℕ}
    (hv : Chain v) (hi : v[i]? = some ((n-1)/2)) {T : ℕ}
    (hw : n.size*(i-n.size/3) ≤ T) : 15*n.size^2 < 23*T := by
  have hn := Nat.lt_size.mp (show n.size-1 < n.size by omega)
  have hp : 2 ∣ 2^(n.size-1) := dvd_pow_self _ (by omega)
  have he : 2^(n.size-1) ≤ 2^(i+1) := by
    have := hv.exponent_le _ _ hi
    have := Nat.odd_iff.mp ho
    rw [pow_succ]
    omega
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  have hl : 15*n.size < 23*(i-n.size/3) := by omega
  have hh := Nat.mul_lt_mul_of_pos_left hl (by omega : 0 < n.size)
  nlinarith only [hh,hw]

private theorem strip {u c : ℕ} (hc0 : 0 < c) (hl : c*8190 < u) (hd : u ∣ c*n) :
    ∃ d, 8190 < d ∧ d ∣ u ∧ d ∣ n := by
  let g := u.gcd c
  have hu : g ∣ u := Nat.gcd_dvd_left _ _
  have hv : g ∣ c := Nat.gcd_dvd_right _ _
  have h := Nat.le_of_dvd hc0 hv
  have hp := Nat.pos_of_dvd_of_pos hv hc0
  have hc : Nat.Coprime (u/g) (c/g) := Nat.coprime_div_gcd_div_gcd hp
  refine ⟨u/g,?_,Nat.div_dvd_of_dvd hu,?_⟩
  · have := Nat.mul_le_mul_right (u/g) h
    rw [Nat.mul_div_cancel' hu] at this
    by_contra! le
    have := Nat.mul_le_mul_left c le
    omega
  · apply hc.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hp
    rw [Nat.mul_div_cancel' hu,← mul_assoc,Nat.mul_div_cancel' hv]
    exact hd

theorem octave {x : ℕ} (hm : 131072 ≤ m) (hb : m ≤ n.size) (ho : Odd n)
    (hx : x^8 = 15*n+1) : ∃ z, Bad m n z := by
  have hn := Nat.lt_size.mp (show 160 < n.size by omega)
  have hl : 123001 < x := by
    by_contra! hu
    have := Nat.pow_le_pow_left hu 8
    norm_num at hn this
    omega
  have hodd : Odd (x-1) := by
    rw [Nat.odd_iff] at ho ⊢
    have ht := Nat.pow_mod x 8 2
    by_cases h : x%2 = 1
    · rw [hx,h] at ht
      norm_num at ht
      omega
    · omega
  have hf : 15*n = (x-1)*(x+1)*((x^2+1)*(x^4+1)) := by
    rw [show 15*n = x^8-1 by omega]
    zify [show 1 ≤ x^8 by omega,show 1 ≤ x by omega]
    ring
  obtain ⟨d,hd,hdx,hdn⟩ := strip (n := n) (by decide : 0 < 15) (by omega : 15*8190 < x-1)
    (by rw [hf]; exact (dvd_mul_right _ _).trans (dvd_mul_right _ _))
  obtain ⟨e,he,hex,hen⟩ := strip (n := n) (by decide : 0 < 15) (by omega : 15*8190 < x+1)
    (by rw [hf]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _))
  have hc : Nat.Coprime (x-1) (x+1) := by
    rw [show x+1 = x-1+2 by omega,Nat.coprime_self_add_right]
    exact (Nat.coprime_two_left.mpr hodd).symm
  apply reach hm hb ho hdn hen (by omega) he (Nat.Coprime.of_dvd hdx hex hc)
  have hw : x^2 < 2^(WordScan.width n.size) := by
    by_contra! h
    have ht := Nat.pow_le_pow_left h 4
    rw [← pow_mul,← pow_mul] at ht
    have he' : 2^(n.size+4) ≤ 2^(WordScan.width n.size * 4) :=
      Nat.pow_le_pow_right (by decide) (by unfold WordScan.width; omega)
    rw [pow_add] at he'
    have := Nat.lt_size_self n
    norm_num at he' ht
    omega
  have ht := Nat.mul_le_mul (Nat.le_of_dvd (by omega) hdx) (Nat.le_of_dvd (by omega) hex)
  rw [Nat.sub_mul,one_mul,mul_add,mul_one,← sq] at ht
  omega

/-- 每个奇数都先请求一次 2。后续请求可由任意确定性规则生成。 -/
def requests (tail : ℕ → List ℕ) (n : ℕ) := 2 :: tail n

theorem half {z : Bits} (h : Bad m n z) (hm : 131072 ≤ m)
    (auth : ℕ → Bool) (tail : ℕ → List ℕ) :
    Prefix.Reuse.test auth n (value n z) (requests tail n) =
      ⟨false,[(n-1)/2],[],none⟩ := by
  have := Nat.odd_iff.mp h.live.2.1
  exact trace h hm le_rfl (by omega : 2 ∣ n-1) auth (tail n)

open BitRace.EF.Criterion.Mont BitRace.EF.Criterion.MulDigit BitRace.EF.Criterion.Sweep in
theorem incompatible {S : Type} {enc : Lane 16384 ≃ Column (MulDigit.width 16384)}
    {ext : Mont.Ext 16384} (J : Dispatch.Job enc ext m S) {z : Bits}
    (h : Bad m n z) (hm : 131072 ≤ m)
    (limit : ∀ n z, Dispatch.reached 16384 m n z → 23*J.steps n z ≤ 15*n.size^2)
    {v : List ℕ} (hv : Chain v) (hi : v[i]? = some ((n-1)/2)) :
    J.steps n z < n.size*(i-n.size/3) := by
  by_contra! paid
  have hb := h.live.1
  exact (not_lt_of_ge (limit n z h.live)) (budget (by omega) h.live.2.1 hv hi paid)

theorem spaced {p : ℕ} (hm : 131072 ≤ m) (hb : m ≤ n.size) (ho : Odd n)
    (hp : Odd p) (hn : 2^(15*p) = 32767*n+1) : ∃ z, Bad m n z := by
  have hsize : 15*p ≤ n.size+15 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [hn,pow_add]
    have := Nat.lt_size_self n
    norm_num
    omega
  have hl : 32 < p := by
    by_contra! h
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 15*p ≤ 480)
    rw [hn] at ht
    have := Nat.lt_size.mp (show 480 < n.size by omega)
    omega
  let x := 2^p
  have hx : 2^32 ≤ x := Nat.pow_le_pow_right (by decide) hl.le
  have he : x^15 = 32767*n+1 := by unfold x; rw [← pow_mul,mul_comm p,hn]
  have hf : (x-1)*(x^2+x+1) ∣ 32767*n := by
    refine ⟨x^12+x^9+x^6+x^3+1,?_⟩
    rw [show 32767*n = x^15-1 by omega]
    zify [show 1 ≤ x^15 by omega,show 1 ≤ x by omega]
    ring
  obtain ⟨d,hd,hdx,hdn⟩ := strip (by decide : 0 < 32767)
    (by omega : 32767*8190 < x-1) ((dvd_mul_right _ _).trans hf)
  obtain ⟨e,he',hex,hen⟩ := strip (by decide : 0 < 32767)
    (by omega : 32767*8190 < x^2+x+1) ((dvd_mul_left _ _).trans hf)
  have hr : x ≡ 2 [MOD 3] := by
    unfold x
    obtain ⟨j,hj⟩ := hp
    rw [hj,pow_succ,pow_mul]
    have h := (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow j
    simpa using h.mul_right 2
  have hc : Nat.Coprime (x-1) (x^2+x+1) := by
    have hu : x^2+x+1 = (x-1)*(x+2)+3 := by
      zify [show 1 ≤ x by omega]
      ring
    rw [Nat.ModEq] at hr
    apply Nat.coprime_of_dvd
    intro r hp hd he
    rw [hu] at he
    have hd3 := (Nat.dvd_add_right (hd.trans (dvd_mul_right _ _))).mp he
    have : r = 3 := (Nat.dvd_prime Nat.prime_three).mp hd3 |>.resolve_left hp.ne_one
    subst r
    omega
  apply reach hm hb ho hdn hen (by omega) he' (Nat.Coprime.of_dvd hdx hex hc)
  have ht := Nat.mul_le_mul (Nat.le_of_dvd (by omega) hdx) (Nat.le_of_dvd (by omega) hex)
  have hl' : (x-1)*(x^2+x+1) ≤ x^3 := by
    zify [show 1 ≤ x by omega]
    linarith
  refine ht.trans (hl'.trans ?_)
  unfold x
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold WordScan.width; omega)

theorem composite {z : Bits} (h : Bad m n z) : ¬ n.Prime := by
  intro hp
  have hu := Nat.ModEq.pow_totient
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h.pos h.lt)).symm
  rw [Nat.totient_prime hp,Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt] at hu
  exact h.fail hu

set_option maxHeartbeats 600000 in
/-- 不用未证的素数分布假设。每个起点取一个更大的奇项数。 -/
theorem unbounded (m b : ℕ) (hm : 131072 ≤ m) :
    ∃ n z, b < n.size ∧ ¬ n.Prime ∧ Bad m n z ∧
      ∀ auth tail, Prefix.Reuse.test auth n (value n z) (requests tail n) =
        ⟨false,[(n-1)/2],[],none⟩ := by
  let p := 2*(m+b+2)+1
  have hp : Odd p := ⟨_,rfl⟩
  have he : 2^(15*p) ≡ 1 [MOD 32767] := by
    rw [pow_mul]
    simpa using (show (2:ℕ)^15 ≡ 1 [MOD 32767] by decide).pow p
  obtain ⟨n,hn⟩ : ∃ n, 2^(15*p) = 32767*n+1 := by
    have ht := Nat.div_add_mod (2^(15*p)) 32767
    rw [he, Nat.mod_eq_of_lt (by decide : 1 < 32767)] at ht
    exact ⟨_,ht.symm⟩
  have ho : Odd n := by
    have ht : 2 ∣ 2^(15*p) := dvd_pow_self _ (by unfold p; omega)
    rw [hn,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod] at ht
    rw [Nat.odd_iff]
    norm_num at ht
    omega
  have hb : m+b < n.size := by
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show m+b+16 ≤ 15*p by unfold p; omega)
    rw [hn,pow_add] at ht
    apply Nat.lt_size.mpr
    norm_num at ht
    omega
  obtain ⟨z,h⟩ := spaced hm (by omega : m ≤ n.size) ho hp hn
  exact ⟨n,z,by omega,composite h,h,half h hm⟩

open BitRace.EF.Criterion.Mont BitRace.EF.Criterion.MulDigit BitRace.EF.Criterion.Sweep in
theorem ready {S : Type} {enc : Lane 16384 ≃ Column (MulDigit.width 16384)}
    {ext : Mont.Ext 16384} (J : Dispatch.Job enc ext m S) (safe : J.Safe)
    {z : Bits} (h : Bad m n z) :
    Runs J.L J.q [] (stack (Frame.ready enc ext (limbs n.size 16384) n (Marked.base z)) []) []
      (TwoTests.ticks (J.steps n z) false) := by
  have hv : J.yes n z = false :=
    Bool.eq_false_iff.mpr fun ok => composite h (safe n z h.live ok)
  have run := J.run n z h.live
  rwa [hv] at run

/-- 回归时可用已知因子上的小余数证明失败，无须把因子作为后继输入。 -/
theorem by_factor {z : Bits} (hm : 131072 ≤ m) (h : Dispatch.reached 16384 m n z)
    (hd : d ∣ n) (hl : 1 < d) (fail : (value n z)^(n-1)%d ≠ 1) : Bad m n z := by
  have ⟨hb,ho,hz,_⟩ := h
  have hn := ho.pos
  have : NeZero n := ⟨hn.ne'⟩
  have cr : (radix n).Coprime n := by
    unfold radix
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr ho
  have ha : Marked.base z ≡ value n z*radix n [MOD n] := represented hn cr
  have ht := Frame.raw_base (by omega : 2048 ≤ n.size) hz
  refine ⟨h,?_,ZMod.val_lt _,?_⟩
  · by_contra! he
    rw [Nat.ModEq,Nat.mod_eq_of_lt ht.2,show value n z = 0 by omega,zero_mul,Nat.zero_mod] at ha
    exact ht.1.ne' ha
  · intro eq
    have hh : (value n z)^(n-1) ≡ 1 [MOD n] := by
      rw [Nat.ModEq,Nat.mod_eq_of_lt (by have := Nat.le_of_dvd hn hd; omega : 1 < n)]
      exact eq
    have hf := hh.of_dvd hd
    rw [Nat.ModEq,Nat.mod_eq_of_lt hl] at hf
    contradiction

end BitRace.Replay.Composite.LiveReuse
