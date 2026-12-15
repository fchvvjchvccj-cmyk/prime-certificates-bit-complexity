import BitRace.Replay.SquarePart
import BitRace.Replay.EighthPrice

/-! 方幂分支直接覆盖三元积大阶门槛。短投影的指数至多是输入的
    三分之二位长上取整。实际达到的字必须使用标记和缩放后的底数。 -/

namespace BitRace.ShortOrder.SquarePart
open Dispatch Replay Prefix.Reuse Triples EF.Criterion EF.Criterion.MulDigit
open Marked.MontGuard EF.Criterion.Mont EF.Criterion.Sweep Finset
variable {K M p n T q k v : ℕ} {z : Bits}

theorem quotient (eq : n-1=T^2*v) (small : v < T) :
    (v*T)^3 < ((2:ℕ)^n.size)^2 := by
  calc
    _ = v*(v^2*T^3) := by ring
    _ ≤ T*(v^2*T^3) := Nat.mul_le_mul_right _ small.le
    _ = (T^2*v)^2 := by ring
    _ < _ := by
      rw [← eq]
      exact Nat.pow_lt_pow_left ((Nat.sub_le n 1).trans_lt (Nat.lt_size_self n)) (by decide)

theorem width (eq : n-1=T^2*v) (small : v < T) :
    (v*T).size ≤ (2*n.size+2)/3 := by
  have lo := quotient eq small
  rw [← pow_mul] at lo
  apply Nat.size_le.mpr
  by_contra! high
  have a := Nat.pow_le_pow_left high 3
  rw [← pow_mul] at a
  exact lo.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans a)

structure Fits (n q k v : ℕ) : Prop where
  prime : q.Prime
  pos : 1<n
  eq : n-1=(q^k)^2*v
  small : v < q^k

theorem on_word (h : Fits n q k v) (hb : 2048 ≤ n.size) (live : reached K M n z) :
    probe n (current K n z) (q^k) v = true ↔ n.Prime ∧
      ((Marked.base z:ZMod n)*scale K n)^(v*q^k) ≠ 1 := by
  let : NeZero n := ⟨by have := h.pos;omega⟩
  obtain ⟨lo,lt⟩ := Sixth.range le_rfl (show reached K 2048 n z from ⟨hb,live.2⟩)
  rw [iff_prime h.prime h.pos h.eq h.small lo lt,current,decode,ZMod.natCast_zmod_val,scale]

theorem cover (hp : p.Prime) (h : Fits p q k v) (hb : 131072 ≤ p.size)
    (big : M ≤ p.size) (len : z.length = WordScan.width p.size) (good : great K p z) :
    reached K M p z ∧ probe p (current K p z) (q^k) v = true := by
  have live := great_reaches hp hb big len good
  refine ⟨live,(on_word h (by omega) live).mpr ⟨hp,?_⟩⟩
  intro eq
  have ord := orderOf_dvd_of_pow_eq_one eq
  have pos : 0<v*q^k := by
    have hv : 0<v := Nat.pos_of_ne_zero (fun e => by
      have he := h.eq
      rw [e,mul_zero] at he
      have := h.pos
      omega)
    have := h.prime.pos
    positivity
  have hi := width h.eq h.small
  have up : (v*q^k).size ≤ target p.size 4 := by unfold target;omega
  exact good.not_ge ((Nat.le_of_dvd pos ord).trans (Nat.size_le.mp up).le)

variable {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (J : Job e d M S)

def Served (p q k v : ℕ) := ∀ z, reached K M p z →
    probe p (current K p z) (q^k) v = true → J.yes p z = true

theorem rare (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hp : p.Prime) (big : M ≤ p.size) (h : Fits p q k v) (seen : Served J p q k v) :
    2 * (p.size : ℚ) * (1 - ((J.core hk hm).tree p).mass) < 1 := by
  let C := J.core hk hm
  let D := (C.tree p).bad
  have len (z) (hz : z ∈ D) := (C.leaf p z).mp (mem_filter.mp hz).1
  have bad (z) (hz : z ∈ D) : orderOf ((Marked.base z : ZMod p)*scale K p) ≤ 2^target p.size 4 := by
    by_contra! strong
    obtain ⟨live,hit⟩ := cover hp h (by omega) big (len z hz) (K := K) strong
    have yes := (J.core_yes hk hm big (len z hz)).mpr ⟨live,seen z live hit⟩
    exact ((mem_filter.mp hz).2 (((C.spec p z (len z hz)).2).trans yes)).elim
  have count := marked.large_bad hp (scale_ne hp (by omega) K) (by omega) (ordinary (by omega)) len bad
  apply OrderSample.rare (u := D.card) le_rfl
  intro z hz
  rw [len z hz]
  exact Nat.size_le.mpr count

end BitRace.ShortOrder.SquarePart
