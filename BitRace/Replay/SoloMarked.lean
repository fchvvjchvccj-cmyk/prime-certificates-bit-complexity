import BitRace.Replay.RootWord
import RaceSoloTest

/-! 主仓第十轮单因子判据。H 决定排除窗，Q 决定成功概率。
    下面只在相应前提成立时把它接到缩放短字及五次模乘前筛。 -/

namespace BitRace.PlusTrace.Solo.MarkedWord
open ShortOrder.Triples ShortOrder.Prefix.Reuse ShortOrder.SquarePart
open Marked.MontGuard Finset
variable {K n p a q k v w r h i s : ℕ} {z : Bits} {c : Job}


theorem period_bits (h : Valid n c) (gain : n < c.Q^3) :
    c.E.size ≤ (2*n.size+2)/3 := by
  have pos : 0<c.Q := pow_pos h.prime.pos _
  have low : c.E<c.Q^2 := by
    apply (Nat.mul_lt_mul_right pos).mp
    rw [← h.split,← pow_succ]
    exact lt_of_le_of_lt (Nat.sub_le _ _) gain
  have exactBound : c.E^3 < (2^n.size)^2 := by
    calc
      c.E^3 = c.E^2*c.E := by ring
      _ ≤ c.E^2*c.Q^2 := Nat.mul_le_mul_left _ low.le
      _ = (n-1)^2 := by rw [h.split,mul_pow]
      _ < _ := Nat.pow_lt_pow_left ((Nat.sub_le n 1).trans_lt (Nat.lt_size_self n)) (by decide)
  rw [← pow_mul] at exactBound
  apply Nat.size_le.mpr
  by_contra! large
  have ht := Nat.pow_le_pow_left large 3
  rw [← pow_mul] at ht
  exact exactBound.not_ge ((Nat.pow_le_pow_right (by decide : 0<2) (by omega)).trans ht)

def run (K n : ℕ) (c : Job) (z : Bits) :=
  !Frame.reject K n (Marked.base z) && test n c (current K n z)

theorem safe (h : Valid n c) (yes : run K n c z = true) : n.Prime :=
  Solo.sound h ((Bool.and_eq_true _ _).mp yes).2

theorem lost (hp : p.Prime) (hb : 131072 ≤ p.size) (h : Valid p c)
    (short : 2*(w+4) ≤ p.size) (len : z.length=w) (miss : run K p c z ≠ true) :
    ((Marked.base z:ZMod p)*Dispatch.scale K p)^12=1 ∨
    ((Marked.base z:ZMod p)*Dispatch.scale K p)^c.E=1 := by
  let : Fact p.Prime := ⟨hp⟩
  have cast : (current K p z:ZMod p) = (Marked.base z:ZMod p)*Dispatch.scale K p := by
    rw [current,decode,ZMod.natCast_zmod_val,Dispatch.scale]
  rw [← cast]
  obtain ⟨pos,lt⟩ := Tiny.raw short len
  obtain ⟨a,b⟩ := Tiny.clean hp hb short len K
  by_cases front : Frame.reject K p (Marked.base z) = true
  · exact Or.inl (orderOf_dvd_iff_pow_eq_one.mp ((exit_iff hp pos lt).mp front))
  right
  by_contra ne
  exact miss ((Bool.and_eq_true _ _).mpr
    ⟨by simp [Bool.eq_false_iff.mpr front], (Solo.prime_iff h a b).mpr ne⟩)

theorem counted {D : Finset Bits} (hp : p.Prime) (hb : 131072 ≤ p.size)
    (h : Valid p c) (room : PowerRoom p.size i w r (c.E.size+4))
    (len : ∀ z ∈ D, z.length=w) (miss : ∀ z ∈ D, run K p c z ≠ true) :
    2*p.size*2^r*D.card < 2^w :=
  either_kernel hp h.period (Dispatch.scale_ne hp (by omega) K) room len
    (fun z hz => lost hp hb h room.short (len z hz) (miss z hz))

theorem narrow (hb : 131072 ≤ p.size) (h : Valid p c)
    (gain : p<c.Q^3) (hr : r ≤ p.size.size) :
    PowerRoom p.size (depth p.size r (rootLimit p.size)) (Tiny.width p.size r) r (c.E.size+4) := by
  have cap := (Tiny.parameters hb hr).2.2
  have low : c.E.size+4 ≤ rootLimit p.size := Nat.add_le_add_right (period_bits h gain) _
  exact ⟨cap.short,cap.fit,(Nat.add_le_add_left low _).trans cap.save⟩

def half (q k v : ℕ) : Job := ⟨q,k,k,v⟩

theorem half_data (fit : Fits n q k v) :
    Valid n (half q k v) ∧ n<(half q k v).Q^3 := by
  have gain := over_cube fit.eq fit.pos fit.small
  have low : 0<k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at gain
    have := fit.pos
    omega
  refine ⟨⟨fit.pos,fit.prime,low,?_,?_⟩,gain⟩
  · change n-1=v*q^k*q^k
    rw [fit.eq];ring
  · exact gain.trans_le (Nat.pow_le_pow_left (Nat.pow_le_pow_right fit.prime.pos
      (Nat.le_succ k)) _)

theorem half_eq (fit : Fits n q k v) (lo : 0<a) (lt : a<n) :
    test n (half q k v) a = probe n a (q^k) v := by
  apply Bool.eq_iff_iff.mpr
  have data := (half_data fit).1
  rw [iff_prime fit.prime fit.pos fit.eq fit.small lo lt]
  constructor
  · intro ht
    have hp := Solo.sound data ht
    let : Fact n.Prime := ⟨hp⟩
    exact ⟨hp,(Solo.prime_iff data lo lt).mp ht⟩
  · rintro ⟨hp,ne⟩
    let : Fact n.Prime := ⟨hp⟩
    exact (Solo.prime_iff data lo lt).mpr ne

end BitRace.PlusTrace.Solo.MarkedWord
