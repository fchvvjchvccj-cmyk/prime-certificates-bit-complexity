import HighTable
import HighOrder

/-! 对第九种周期，唯一可能多出的十一分等价于所有素因子满足同一十八次幂等式。 -/
namespace BitRace.OrbitEnd.Credit.High.Table
open Replay.Composite ShapeTest.Power DuoGate

theorem orderN : IsPrimitiveRoot (N:ZMod 3061) 18 := by
  rw [show (N:ZMod 3061)=1426 by decide +kernel,IsPrimitiveRoot.iff (by decide)]
  exact ⟨by decide,by intro i lo hi; interval_cases i <;> decide⟩

theorem single (x : Bool) : Packet.Valid N 9 ⟨3061,x⟩ ↔ uniform N 3061 18 ∧ x=false := by
  rw [exactPacket (by norm_num) (by decide) orderN]
  cases x <;> norm_num

def extended : List Packet := [⟨2,true⟩,⟨7,false⟩,⟨3061,false⟩,⟨exponent,true⟩]

theorem yes (u : uniform N 3061 18) :
    IsGreatest {s | ∃ V, Good N 9 V ∧ total V = s} 49 := by
  obtain ⟨ok,_,cap⟩ := range (by decide : 1≤9) (by decide)
  constructor
  · refine ⟨extended,⟨by unfold Ordered extended; decide +kernel,?_⟩,by decide⟩
    intro a m
    by_cases e : a=⟨3061,false⟩
    · exact e.symm ▸ (single false).mpr ⟨u,rfl⟩
    apply ok.2
    have old : offer N 9 exponent (small 9) = [⟨2,true⟩,⟨7,false⟩,⟨exponent,true⟩] :=
      by decide +kernel
    rw [old]
    simp [extended,e] at m ⊢
    exact m
  · rintro s ⟨V,hV,rfl⟩
    exact cap V hV

theorem no (u : ¬uniform N 3061 18) :
    IsGreatest {s | ∃ V, Good N 9 V ∧ total V = s} 38 := by
  obtain ⟨ok,s,_⟩ := range (by decide : 1≤9) (by decide)
  refine ⟨⟨_,ok,s⟩,?_⟩
  rintro t ⟨V,hV,rfl⟩
  have hn : 1 ≤ N := by decide +kernel
  have part := subset hn (by decide : 0<9) sharp.2.1 counter.1
    (prime_list (by decide : 1≤9) (by decide)) (cover ⟨8,by decide⟩) hV
  have sub : V.map Packet.h ⊆ [2,3,exponent,7,19] := by
    intro h m
    have inList : h ∈ [2,3,exponent,7,19,3061] := part m
    have ne : h≠3061 := by
      obtain ⟨⟨z,x⟩,m',rfl⟩ := List.mem_map.mp m
      change z≠3061
      rintro rfl
      exact u ((single x).mp (hV.2 _ m')).1
    simpa [ne] using inList
  exact (withList hn (by decide) sharp.2.1 counter.1 hV sub).trans (by decide +kernel)

theorem jump : (∃ V, Good N 9 V ∧ 38 < total V) ↔ uniform N 3061 18 := by
  constructor
  · rintro ⟨V,v,t⟩
    by_contra neg
    exact t.not_ge ((no neg).2 ⟨V,v,rfl⟩)
  · intro u
    obtain ⟨V,v,t⟩ := (yes u).1
    exact ⟨V,v,by omega⟩

end BitRace.OrbitEnd.Credit.High.Table
