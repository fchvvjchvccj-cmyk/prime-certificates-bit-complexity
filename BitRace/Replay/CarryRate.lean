import BitRace.Replay.CarryRise

/-! 根集合同时包括五次前筛拒绝的全部字和后继投影失败的字。
    只使用等长抽样器和实际缩放，不独立相加两次失败概率。 -/

namespace BitRace.ShortOrder.Carry

open Replay ShortOrder.Prefix.Reuse ShortOrder.Triples Dispatch Marked.MontGuard Finset
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep

variable {p w d K M : ℕ} {z : Bits}

theorem guard_in (hp : p.Prime) (hb : 2048 ≤ p.size) (len : z.length = WordScan.width p.size)
    (eq : p-1=w*2^(d+1)) (room : 4 ∣ w) (no : Frame.reject K p (Marked.base z) = true) :
    ((Marked.base z : ZMod p)*scale K p)^w = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let x := (Marked.base z : ZMod p)*scale K p
  obtain ⟨lo,lt⟩ := Frame.raw_base hb len
  have nz : x ≠ 0 := mul_ne_zero (fun he => Nat.not_dvd_of_pos_of_lt lo lt
    ((ZMod.natCast_eq_zero_iff _ _).mp he)) (scale_ne hp hb _)
  have dv := (Frame.rejects_exactly hp hb len).mp no
  rw [decode,ZMod.natCast_zmod_val] at dv
  have one : x^12 = 1 := orderOf_dvd_iff_pow_eq_one.mp dv
  have dy : orderOf (x^w) ∣ 2^(d+1) := orderOf_dvd_of_pow_eq_one (by
    rw [← pow_mul,← eq,ZMod.pow_card_sub_one_eq_one nz])
  have tr : orderOf (x^w) ∣ 3 := by
    apply orderOf_dvd_of_pow_eq_one
    obtain ⟨j,hj⟩ := room
    rw [← pow_mul,hj,show 4*j*3=12*j by ring,pow_mul,one,one_pow]
  have cp : orderOf (x^w) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp tr with h|h
    · exact h
    · rw [h] at dy
      exact ((by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dy)).elim
  exact orderOf_eq_one_iff.mp cp

theorem root_or_success (hp : p.Prime) (hb : 2048 ≤ p.size) (big : M ≤ p.size)
    (len : z.length = WordScan.width p.size) (eq : p-1=w*2^(d+1)) (room : 4 ∣ w) :
    ((Marked.base z : ZMod p)*scale K p)^w = 1 ∨
      reached K M p z ∧ trial p (current K p z) w d = true := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases g : Frame.reject K p (Marked.base z) = true
  · exact .inl (guard_in hp hb len eq room g)
  have live : reached K M p z :=
    ⟨big,Job.no_even_prime hp hb,len,Bool.eq_false_iff.mpr g⟩
  by_cases root : ((Marked.base z : ZMod p)*scale K p)^w = 1
  · exact .inl root
  right
  refine ⟨live,?_⟩
  obtain ⟨lo,lt⟩ := Sixth.range le_rfl (show reached K 2048 p z from ⟨hb,live.2⟩)
  apply (match_iff hp lo lt (Mont.big (by omega)) eq).mpr
  rw [current,decode,ZMod.natCast_zmod_val]
  exact root

variable {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d' : Mont.Ext K}
    (J : Job e d' M S)

def Served (p w d : ℕ) := ∀ z, reached K M p z → trial p (current K p z) w d = true →
    J.yes p z = true

theorem rare (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hp : p.Prime) (big : M ≤ p.size) (eq : p-1=w*2^(d+1))
    (room : 4 ∣ w) (give : loss p.size ≤ d+1) (seen : Served J p w d) :
    2 * (p.size : ℚ) * (1 - ((J.core hk hm).tree p).mass) < 1 := by
  have hb : 2048 ≤ p.size := by omega
  let C := J.core hk hm
  let D := (C.tree p).bad
  have len (z) (hz : z ∈ D) := (C.leaf p z).mp (mem_filter.mp hz).1
  have bad (z) (hz : z ∈ D) : ((Marked.base z : ZMod p)*scale K p)^w = 1 := by
    rcases root_or_success (K := K) hp hb big (len z hz) eq room with root|⟨atz,hit⟩
    · exact root
    have yes := (J.core_yes hk hm big (len z hz)).mpr ⟨atz,seen z atz hit⟩
    exact ((mem_filter.mp hz).2 (((C.spec p z (len z hz)).2).trans yes)).elim
  have hu : 0 < w := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,zero_mul] at eq
    have := hp.one_lt;omega
  have hi : w * 2^loss p.size < 2^p.size := by
    have bound := Nat.mul_le_mul_left w (Nat.pow_le_pow_right (by decide : 0 < 2) give)
    rw [← eq] at bound
    exact (bound.trans (Nat.sub_le p 1)).trans_lt (Nat.lt_size_self _)
  have count := marked.fixed hp (scale_ne hp hb K) (ordinary hb) hu hi len bad
  apply OrderSample.rare (u := D.card) le_rfl
  intro z hz
  rw [len z hz]
  exact Nat.size_le.mpr count

end BitRace.ShortOrder.Carry
