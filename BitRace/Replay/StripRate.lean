import BitRace.Replay.StripPower
import BitRace.Replay.EighthPrice

/-! 前筛拒绝和前驱侧退化合为指数 3w 的根集合。
    只给计数使用，执行时无须再计算这个三倍指数。 -/

namespace BitRace.PlusTrace.EuclidStrip.Single

open Replay ShortOrder.Prefix.Reuse ShortOrder.Triples Dispatch Marked.MontGuard Finset
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep

variable {K M p n q s u r d v w : ℕ} {z : Bits}

structure Data (n s u q r d v : ℕ) : Prop where
  right : n+1=2^(s+2)*u
  four : n%4=3
  odd : Odd u
  prime : q.Prime
  oddq : Odd q
  left : n = q^(r+1+d)*v+1
  width : n < (2^(s+2)*q^(r+1))^3

theorem pass (h : Data n s u q r d v) (live : reached K M n z) (hb : 2048 ≤ n.size) :
    test n (current K n z) s u q r d v = true ↔
    n.Prime ∧ ((Marked.base z:ZMod n)*scale K n)^(v*q^r) ≠ 1 := by
  obtain ⟨lo,lt⟩ := Sixth.range le_rfl (show reached K 2048 n z from ⟨hb,live.2⟩)
  let : NeZero n := ⟨by omega⟩
  rw [test_iff h.right h.four h.odd h.prime h.oddq h.left h.width lo lt,
    current,Marked.MontGuard.decode,ZMod.natCast_zmod_val,scale]

theorem pre (hp : p.Prime) (hb : 2048 ≤ p.size) (len : z.length = WordScan.width p.size)
    (eq : p-1=w*q^(d+1)) (odd : Odd q)
    (no : Frame.reject K p (Marked.base z) = true) :
    ((Marked.base z:ZMod p)*scale K p)^(3*w) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let x := (Marked.base z:ZMod p)*scale K p
  obtain ⟨lo,lt⟩ := Frame.raw_base hb len
  have nz : x ≠ 0 := mul_ne_zero (fun he => Nat.not_dvd_of_pos_of_lt lo lt
    ((ZMod.natCast_eq_zero_iff _ _).mp he)) (scale_ne hp hb _)
  have dv := (Frame.rejects_exactly hp hb len).mp no
  rw [Marked.MontGuard.decode,ZMod.natCast_zmod_val] at dv
  have one : x^12 = 1 := orderOf_dvd_iff_pow_eq_one.mp dv
  have a : orderOf (x^(3*w)) ∣ 4 := orderOf_dvd_of_pow_eq_one (by
    rw [← pow_mul,show 3*w*4=12*w by ring,pow_mul,one,one_pow])
  have b : orderOf (x^(3*w)) ∣ q^(d+1) := orderOf_dvd_of_pow_eq_one (by
    rw [← pow_mul,mul_assoc,← eq,mul_comm,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow])
  have cp : Nat.Coprime 4 (q^(d+1)) :=
    ((Nat.coprime_two_left.mpr odd).pow_left 2).pow_right _
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cp a b)

theorem automatic (hq : q.Prime) (depth : loss p.size + 2 ≤ d+1) :
    3*2^loss p.size ≤ q^(d+1) := by
  calc
    _ ≤ (2:ℕ)^(loss p.size+2) := by rw [pow_add];omega
    _ ≤ 2^(d+1) := Nat.pow_le_pow_right (by decide) depth
    _ ≤ _ := Nat.pow_le_pow_left hq.two_le _

variable {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d' : Mont.Ext K}
    (J : Job e d' M S)

def Served (p s u q r d v : ℕ) := ∀ z, reached K M p z →
    test p (current K p z) s u q r d v = true → J.yes p z = true

theorem rare (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hp : p.Prime) (big : M ≤ p.size) (h : Data p s u q r d v)
    (give : 3*2^loss p.size ≤ q^(d+1)) (seen : Served J p s u q r d v) :
    2 * (p.size : ℚ) * (1 - ((J.core hk hm).tree p).mass) < 1 := by
  have hb : 2048 ≤ p.size := by omega
  let C := J.core hk hm
  let D := (C.tree p).bad
  let w := v*q^r
  have eq : p-1=w*q^(d+1) := parameter h.left
  have len (z) (hz : z ∈ D) := (C.leaf p z).mp (mem_filter.mp hz).1
  have bad (z) (hz : z ∈ D) : ((Marked.base z : ZMod p)*scale K p)^(3*w) = 1 := by
    by_cases no : Frame.reject K p (Marked.base z) = true
    · exact pre hp hb (len z hz) eq h.oddq no
    have live : reached K M p z :=
      ⟨big,Job.no_even_prime hp hb,len z hz,Bool.eq_false_iff.mpr no⟩
    by_cases root : ((Marked.base z : ZMod p)*scale K p)^w = 1
    · rw [mul_comm 3 w,pow_mul,root,one_pow]
    have hit := (pass h live hb).mpr ⟨hp,root⟩
    have yes := (J.core_yes hk hm big (len z hz)).mpr ⟨live,seen z live hit⟩
    exact ((mem_filter.mp hz).2 (((C.spec p z (len z hz)).2).trans yes)).elim
  have hu : 0 < 3*w := by
    by_contra! he
    rw [show w=0 by omega,zero_mul] at eq
    have := hp.one_lt
    omega
  have hi : 3*w * 2^loss p.size < 2^p.size := by
    have bound := Nat.mul_le_mul_left w give
    rw [← eq] at bound
    rw [mul_comm 3 w,mul_assoc]
    exact (bound.trans (Nat.sub_le p 1)).trans_lt (Nat.lt_size_self _)
  have count := marked.fixed hp (scale_ne hp hb K) (ordinary hb) hu hi len bad
  apply OrderSample.rare (u := D.card) le_rfl
  intro z hz
  rw [len z hz]
  exact Nat.size_le.mpr count

end BitRace.PlusTrace.EuclidStrip.Single
