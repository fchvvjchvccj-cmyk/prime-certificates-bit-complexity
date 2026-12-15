import HighPool
import HighDuo

/-! 小模数上遍历全部非零余类，只要都在轨道中，就无需知道输入的分解。 -/
namespace BitRace.OrbitEnd.Credit.High
open Replay.Composite ShapeTest.Power

variable {n b h d : ℕ} {U : List ℕ}

def filled (n d h : ℕ) : Bool :=
  decide ((n%h)^(2*d) % h = 1%h) &&
  (List.range h).all fun r => r == 0 || orbit n r d h

theorem automatic (ph : h.Prime) (hd : 0<d) (sat : filled n d h=true) :
    Packet.Valid n d (best n d h) := by
  have : Fact h.Prime := ⟨ph⟩
  obtain ⟨pow,all⟩ := Bool.and_eq_true_iff.mp sat
  have eq : n^(2*d) ≡ 1 [MOD h] :=
    ((Nat.mod_modEq n h).pow _).symm.trans (of_decide_eq_true pow)
  have nz : (n:ZMod h) ≠ 0 := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at eq
    intro z
    rw [z,zero_pow (by omega)] at eq
    exact zero_ne_one eq
  have cp := (ZMod.isUnit_iff_coprime n h).mp (isUnit_iff_ne_zero.mpr nz)
  refine ⟨ph,⟨⟨ph.one_lt,cp,?_⟩,eq⟩,?_⟩
  · intro p _ dv
    have pos : p%h ≠ 0 := by
      intro e
      exact ph.not_dvd_one (by
        have t := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero e) (dvd_refl h)
        rwa [(cp.of_dvd_left dv).gcd_eq_one] at t)
    have t := List.all_eq_true.mp all (p%h) (List.mem_range.mpr (Nat.mod_lt _ ph.pos))
    simp only [beq_iff_eq, Bool.or_eq_true,pos,false_or] at t
    obtain ⟨i,_,a⟩ := List.any_eq_true.mp t
    have m : p%h ≡ (n%h)^i [MOD h] := of_decide_eq_true a
    have r : p ≡ n^i [MOD h] :=
      (Nat.mod_modEq p h).symm.trans (m.trans ((Nat.mod_modEq n h).pow i))
    refine ⟨i%orderOf (n:ZMod h),Nat.mod_lt _ (OrbitEnd.live ph.one_lt cp),?_⟩
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow] at r ⊢
    rw [← Nat.mod_add_div i (orderOf (n:ZMod h)),pow_add,pow_mul,pow_orderOf_eq_one,
      one_pow,mul_one] at r
    exact r
  · intro yes
    exact ((Nat.mod_modEq n h).pow d).symm.trans (of_decide_eq_true yes)

def offer (n d b : ℕ) (U : List ℕ) : List Packet :=
  [⟨2,true⟩] ++ U.map (best n d) ++ [⟨b,true⟩]

theorem achievable (hb : b.Prime) (big : 2<b) (hd : 0<d)
    (sort : ([2]++U++[b]).Pairwise (· < ·)) (prime : ∀ h ∈ U, Nat.Prime h)
    (full : U.all (filled (ones b) d) = true) :
    Good (ones b) d (offer (ones b) d b U) := by
  have ok := (packets hb big d).1
  constructor
  · have o : ((offer (ones b) d b U).map Packet.h).Pairwise (· < ·) := by
      simpa [offer,List.map_map,Function.comp_def,best] using sort
    exact List.pairwise_map.mp o
  intro a mem
  simp only [offer,List.mem_append,List.mem_singleton,List.mem_map] at mem
  rcases mem with (rfl|⟨h,m,rfl⟩)|rfl
  · exact ok.2 _ List.mem_cons_self
  · exact automatic (prime h m) hd (List.all_eq_true.mp full h m)
  · exact ok.2 _ (by simp [pair])

end BitRace.OrbitEnd.Credit.High
