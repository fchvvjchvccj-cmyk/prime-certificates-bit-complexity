import BitRace.Replay.GapMass
import BitRace.Replay.GapScale
import BitRace.Replay.GapTotient

/-! Subexponential coverage. A positive multiple of the group order
cannot fit into the gap between n-1 and the totient. -/
namespace BitRace.ShortSeeds.Gap
open EF.Criterion

variable {n : ℕ}

theorem upper (hb : 2048 ≤ n.size) : 2 ≤ cutoff n.size ∧ cutoff n.size < n := by
  obtain ⟨_,lo,hi,_⟩ := room hb
  unfold cutoff
  exact ⟨(show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.pow_lt_pow_right (by decide) hi).trans_le (Nat.lt_size.mp (by omega))⟩

theorem prime_of_subgroup (hb : 2048 ≤ n.size)
    (H : Subgroup (ZMod n)ˣ) (seed : Has H (cutoff n.size))
    (div : Nat.card H ∣ n-1) : n.Prime := by
  obtain ⟨lo,hi⟩ := upper hb
  have hn : 1 < n := by omega
  let : NeZero n := ⟨by omega⟩
  have u := units seed
  have odd := Nat.coprime_two_right.mp (u 2 (by decide) lo).symm
  have tot := H.card_subgroup_dvd_card
  conv at tot => rhs; rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  have enough_slots := (room hb).2.1
  have many := primesAt_many enough_slots
  have fit := (bound hb).1.trans
    (Nat.pow_le_pow_right (by decide) (bound hb).2)
  have lower := choose_price many fit (count seed (size hb odd))
  exact enough hn (by omega) u div tot (cost hb lower)

theorem prime_of_rich (hb : 2048 ≤ n.size) (ok : Rich n (cutoff n.size)) : n.Prime := by
  obtain ⟨lo,hi⟩ := upper hb
  let : NeZero n := ⟨by omega⟩
  obtain ⟨g,eq,seed⟩ := ok
  have p : 0 < n-1 := by omega
  obtain ⟨u,rfl⟩ := invertible p eq (show member g g from ⟨1,pow_one _⟩)
  apply prime_of_subgroup hb (Subgroup.zpowers u)
  · intro i hv le
    obtain ⟨k,hk⟩ := seed i hv le
    exact ⟨u^k,Subgroup.pow_mem _ (Subgroup.mem_zpowers u) _,by rw [Units.val_pow_eq_pow_val,hk]⟩
  · rw [Nat.card_zpowers,orderOf_dvd_iff_pow_eq_one]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val,Units.val_one,eq])

theorem criterion (hb : 2048 ≤ n.size) :
    n.Prime ↔ Rich n (cutoff n.size) :=
  ⟨fun hp => rich_of_prime hp (upper hb).2,prime_of_rich hb⟩

theorem table (hb : 2048 ≤ n.size) :
    n.Prime ↔ ∃ l, ∃ x : Table.Label n (cutoff n.size) l, Table.check n (cutoff n.size) l x = true := by
  refine ⟨fun hp => Table.exists_table hp (upper hb).2,?_⟩
  rintro ⟨_,_,yes⟩
  exact prime_of_rich hb (Table.correct yes).2.2

end BitRace.ShortSeeds.Gap
