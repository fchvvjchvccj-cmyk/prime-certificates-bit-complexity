import tools.e3.LargeFactor

/-! 可达输入上的首项、回验及同一路径的实付条件。 -/
namespace BitRace.Replay.Composite.Semiprime

open LiveReuse BitRace.Marked.MontGuard BitRace.EF.Criterion
open BitRace.EF.Criterion.Mont BitRace.EF.Criterion.MulDigit BitRace.EF.Criterion.Sweep
open Classical Finset
noncomputable section

variable {m n p q k i j t : ℕ} {z : Bits}

/-- 不要求请求项是素数。认证失败时不收取回验幂。 -/
theorem Pair.first (h : Pair m n p q) (live : Dispatch.reached 16384 m n z)
    (hk : 2 ≤ k) (hd : k ∣ n-1) (auth : ℕ → Bool) (tail : List ℕ) :
    ShortOrder.Prefix.Reuse.test auth n (value n z) (k::tail) =
      if k = 2 then ⟨false,[(n-1)/k],[],none⟩
      else if auth k then ⟨false,[(n-1)/k,k],[k],none⟩
      else ⟨false,[(n-1)/k],[k],none⟩ :=
  LiveReuse.trace (h.all_live live) h.start hk hd auth tail

/-- 先算商幂，认证成功后再从该余数求 k 次幂。 -/
theorem split_length (hb : 300 ≤ n.size) (ho : Odd n)
    (hd : k ∣ n-1) {v w : List ℕ}
    (hv : Chain v) (hi : v[i]? = some ((n-1)/k))
    (hw : Chain w) (hj : w[j]? = some k) : n.size-1 ≤ i+j := by
  have hn := Nat.lt_size.mp (show n.size-1 < n.size by omega)
  have hp : 2 ∣ 2^(n.size-1) := dvd_pow_self _ (by omega)
  have he : 2^(n.size-1) ≤ 2^(i+j) := by
    have := Nat.odd_iff.mp ho
    rw [pow_add]
    calc
      _ ≤ n-1 := by omega
      _ = (n-1)/k*k := (Nat.div_mul_cancel hd).symm
      _ ≤ _ := Nat.mul_le_mul (hv.exponent_le _ _ hi) (hw.exponent_le _ _ hj)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he

theorem short_length (hb : 300 ≤ n.size) (hk : k ≤ 6)
    (hd : k ∣ n-1) {v : List ℕ} (hv : Chain v)
    (hi : v[i]? = some ((n-1)/k)) : n.size-4 ≤ i := by
  have hn := Nat.lt_size.mp (show n.size-1 < n.size by omega)
  have ht := Nat.lt_size.mp (show 2 < n.size by omega)
  have he : 2^(n.size-1) ≤ 2^(i+3) := by
    have h := Nat.mul_le_mul (hv.exponent_le _ _ hi) hk
    rw [Nat.div_mul_cancel hd] at h
    rw [pow_add]
    norm_num
    have : 0 < 2^i := by positivity
    omega
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  omega

/-- 指定实付的链下标。第一支含半幂、六分之一幂和小首项。
    第二支要求两个幂确有相应的链，收费假设在使用本谓词时另给。 -/
def Span (n t : ℕ) : Prop :=
  (∃ (k : ℕ) (v : List ℕ), 2 ≤ k ∧ k ≤ 6 ∧ k ∣ n-1 ∧ Chain v ∧
    v[t]? = some ((n-1)/k)) ∨
  (∃ (k i j : ℕ) (v w : List ℕ), 2 < k ∧ k ∣ n-1 ∧ Chain v ∧
    v[i]? = some ((n-1)/k) ∧ Chain w ∧ w[j]? = some k ∧ t = i+j)

theorem Span.floor (h : Span n t) (hb : 300 ≤ n.size) (ho : Odd n) :
    n.size-4 ≤ t := by
  rcases h with ⟨_,_,_,hk,hd,hv,hi⟩|⟨_,_,_,_,_,_,hd,hv,hi,hw,hj,rfl⟩
  · exact short_length hb hk hd hv hi
  · have := split_length hb ho hd hv hi hw hj
    omega

theorem Span.slope (h : Span n t) (hb : 300 ≤ n.size) (ho : Odd n) {T : ℕ}
    (pay : n.size*(t-n.size/3) ≤ T) : 15*n.size^2 < 23*T := by
  have := h.floor hb ho
  have cut : 15*n.size < 23*(t-n.size/3) := by omega
  have mul := Nat.mul_lt_mul_of_pos_left cut (show 0 < n.size by omega)
  nlinarith only [mul,pay]

theorem Span.frozen (h : Span n t) (hb : 300 ≤ n.size) (ho : Odd n) {T C : ℕ}
    (hc : C ≤ n.size) (pay : n.size*(t-n.size/4) ≤ T) : CM.V n.size + C < T := by
  have := h.floor hb ho
  have cut : 2*n.size+27 < 3*(t-n.size/4) := by omega
  have mul := Nat.mul_lt_mul_of_pos_left cut (show 0 < n.size by omega)
  have hu := CM.U_upper n.size
  have hv := CM.V_le_U n.size
  nlinarith only [mul,pay,hc,hu,hv]

variable {S : Type} {enc : Lane 16384 ≃ Column (MulDigit.width 16384)}
    {ext : Mont.Ext 16384} (J : Dispatch.Job enc ext m S)

/-- 这是同一条轨迹的条件下界。并不要求任意 Job 使用给定的幂算法。 -/
theorem charged (h : Pair m n p q) (safe : J.Safe)
    (live : Dispatch.reached 16384 m n z) (hs : Span n t)
    (pay : n.size*(t-n.size/3) ≤ J.steps n z) :
    Runs J.L J.q [] (stack (Frame.ready enc ext (limbs n.size 16384) n (Marked.base z)) []) []
      (TwoTests.ticks (J.steps n z) false) ∧
    15*n.size^2 < 23*J.steps n z := by
  have hb := h.start
  have := h.big
  exact ⟨ready J safe (h.all_live live),hs.slope (by omega) h.odd pay⟩

/-- 若每个实际到达的单位字都产生相应支出，则满足斜率的字至多只有例外那么多。 -/
theorem fast_cap (h : Pair m n p q)
    (pay : ∀ z, Dispatch.reached 16384 m n z → (value n z).Coprime n →
      ∃ t, Span n t ∧ n.size*(t-n.size/3) ≤ J.steps n z) :
    q * ((words n).filter (fun z => 23*J.steps n z ≤ 15*n.size^2)).card ≤ 26*count n := by
  apply le_trans _ (density h)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨hw,ht⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hw,fun hl => ?_⟩
  obtain ⟨t,span,cost⟩ := pay z hl.1.live hl.2.2
  have := h.start
  have := h.big
  exact (not_lt_of_ge ht) (span.slope (by omega) h.odd cost)

end
end BitRace.Replay.Composite.Semiprime
