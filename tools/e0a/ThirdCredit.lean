import BitRace.Replay.NormThirdFamily
import TwinCredit
import IndexNine

/-! 三个半阶包再配两个平凡小模数，达到此族在 d=9、指数至多二时的确切上限。 -/
namespace BitRace.NormOrbit.Third
open OrbitEnd OrbitEnd.Credit

def core : List Packet := [⟨7,true⟩,⟨19,true⟩,⟨37,false⟩]
def packets : List Packet := [⟨2,true⟩,⟨3,false⟩]++core

theorem scores : total core=18 ∧ total packets=21 := by decide

theorem residues (t : ℕ) : Index.Tight (value t) := by
  unfold Index.Tight
  rw [reduce t 3 (by decide),reduce t 5 (by decide),reduce t 13 (by decide)]
  decide +kernel

theorem mainPackets (t : ℕ) :
    Good (value t) 9 core ∧ (∀ a ∈ core, Index.Limited (value t) 2 a.h) := by
  obtain ⟨a,b,c⟩ := result t
  have last : Packet.Valid (value t) 9 ⟨37,false⟩ := by
    refine ⟨by decide,⟨⟨by decide,c.cop,?_⟩,?_⟩,by simp⟩
    · intro p pr dv
      obtain ⟨i,hi,g⟩ := c.all p pr dv
      exact ⟨i,c.period.eq_orderOf ▸ hi,g.symm⟩
    · change value t ^ (2*9) ≡ 1 [MOD 37]
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
      exact c.period.pow_eq_one
  constructor
  · refine ⟨by simp [Ordered,core],?_⟩
    intro p m
    simp [core] at m
    rcases m with rfl|rfl|rfl
    · exact Twin.packet (by decide) a (by decide)
    · exact Twin.packet (by decide) b (by decide)
    exact last
  · intro p m
    simp [core] at m
    rcases m with rfl|rfl|rfl
    · exact Index.half a.period
    · exact Index.half b.period
    exact Index.half c.period

theorem trivialPacket {h n : ℕ} (ph : h.Prime) (cp : n.Coprime h)
    (p : IsPrimitiveRoot (n:ZMod h) (h-1)) (dv : h-1 ∣ 18) :
    Eligible n 9 h := by
  let : Fact h.Prime := ⟨ph⟩
  let : NeZero (h-1) := ⟨by have := ph.one_lt;omega⟩
  refine ⟨⟨ph.one_lt,cp,?_⟩,?_⟩
  · intro q _ d
    have u := ((ZMod.isUnit_iff_coprime _ _).mpr (cp.of_dvd_left d)).ne_zero
    obtain ⟨i,hi,eq⟩ := p.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one u)
    rw [← p.eq_orderOf]
    exact ⟨i,hi,(ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_pow,eq])⟩
  · rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
    exact orderOf_dvd_iff_pow_eq_one.mp (p.eq_orderOf ▸ dv)

theorem smallPackets (t : ℕ) : Good (value t) 9 [⟨2,true⟩,⟨3,false⟩] ∧
    (∀ a ∈ [Packet.mk 2 true,⟨3,false⟩], Index.Limited (value t) 2 a.h) := by
  have cp := cop t
  have e : (value t:ZMod 2)=1 := by
    have h := Nat.odd_iff.mp (Nat.coprime_two_left.mp (cp.of_dvd_left (by decide : 2 ∣ 12)))
    rw [←ZMod.natCast_mod (value t) 2,h,Nat.cast_one]
  have p : IsPrimitiveRoot (value t:ZMod 2) (2-1) := by
    rw [e,IsPrimitiveRoot.iff (by decide)];exact ⟨by decide,by omega⟩
  have q : IsPrimitiveRoot (value t:ZMod 3) (3-1) := by
    rw [(residues t).1,IsPrimitiveRoot.iff (by decide)]
    exact ⟨by decide,by intro i lo hi;interval_cases i;decide⟩
  constructor
  · refine ⟨by simp [Ordered],?_⟩
    intro a m
    simp at m
    rcases m with rfl|rfl
    · refine ⟨by decide,trivialPacket (by decide) (cp.of_dvd_left (by decide)).symm p (by decide),?_⟩
      intro _
      change value t^9 ≡ 1 [MOD 2]
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,e,Nat.cast_one,one_pow]
    · exact ⟨by decide,trivialPacket (by decide) (cp.of_dvd_left (by decide)).symm q (by decide),by simp⟩
  · intro a m
    simp at m
    rcases m with rfl|rfl
    · exact Index.full p
    exact Index.full q

theorem optimal (t : ℕ) :
    Good (value t) 9 packets ∧ (∀ a ∈ packets, Index.Limited (value t) 2 a.h) ∧
      ∀ L, Good (value t) 9 L → (∀ a ∈ L, Index.Limited (value t) 2 a.h) → total L ≤ total packets := by
  obtain ⟨hs,ls⟩ := smallPackets t
  obtain ⟨hm,lm⟩ := mainPackets t
  refine ⟨(batch _ _).2.mpr ⟨hs,hm,by simp [core]⟩,?_,?_⟩
  · intro a m
    exact (List.mem_append.mp m).elim (ls a) (lm a)
  · rw [scores.2]
    exact fun _ v l => Index.tightNine (residues t) v l

end BitRace.NormOrbit.Third
