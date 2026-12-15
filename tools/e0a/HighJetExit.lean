import HighJet
import tools.e3.JetCompare

/-! 在实际新筛的入口证明漏筛及单个主素数幂的统一缺口。 -/
namespace BitRace.OrbitEnd.Credit.High.Jet
open Replay Replay.Composite ShapeTest.Power EF.Criterion.Sweep JetGate

variable {d q k b : ℕ} {L : List Packet}

theorem last (i : d=6 ∨ d=12) :
    (uniform N 37 12 → IsGreatest {s | ∃ V, Good N d V ∧ total V=s} (top d)) ∧
    (¬uniform N 37 12 → IsGreatest {s | ∃ V, Good N d V ∧ total V=s} 36) := by
  have lo : 1≤d := by omega
  have hi : d≤12 := by omega
  have t := exactPacket (d:=d) (by norm_num) (by decide) orderN
  have core := (packets exponent_prime (by decide) d).1
  constructor
  · intro u
    let V : List Packet := [⟨2,true⟩,⟨37,decide (d=12)⟩,⟨exponent,true⟩]
    refine ⟨⟨V,⟨by simp [V,Ordered,exponent],?_⟩,?_⟩,?_⟩
    · intro a m
      simp [V] at m
      rcases m with rfl|rfl|rfl
      · exact core.2 _ List.mem_cons_self
      · apply (t _).mpr
        exact ⟨u,by omega,by simp;omega⟩
      exact core.2 _ (by simp [High.pair])
    · unfold V
      rcases i with rfl|rfl <;> decide
    · rintro s ⟨W,v,rfl⟩
      exact (range lo hi).2.2 W v
  · intro neg
    refine ⟨⟨_,core,by decide⟩,?_⟩
    rintro s ⟨V,v,rfl⟩
    have sub : V.map Packet.h ⊆ [2,3,5,exponent,7,13] := by
      intro h m
      have z := possible lo hi v m
      have ne : h≠37 := by
        obtain ⟨⟨x,y⟩,m',rfl⟩ := List.mem_map.mp m
        change x≠37
        rintro rfl
        exact neg ((t y).mp (v.2 _ m')).1
      rcases i with rfl|rfl <;> simpa [candidates,small,ne] using z
    apply (withList (by decide +kernel : 1≤N) lo sharp.2.1 counter.1 v sub).trans
    rcases i with rfl|rfl <;> decide +kernel

theorem deficit (hd : 0<d) (hq : q.Prime) (dv : q^k ∣ N-1) (ok : Good N d L) :
    total (seed (q^k)::L) + 49761 + 149116*(d-1) ≤ N.size*d := by
  have a := seedBound hq dv
  have bnd : total L ≤ 36+81*(d-1) := by
    by_cases small : d≤12
    · have t := (range hd small).2.2 L ok
      exact t.trans (by interval_cases d <;> decide)
    have h := factorBound (by decide +kernel : 2 ≤ N) hd sharp.2.1 counter.1 ok
    rw [pow_mul] at h
    have hi := h.trans_le (Nat.pow_le_pow_left (by decide : modulus^3 ≤ 2^77) d)
    rw [←pow_mul] at hi
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hi
    omega
  change (seed (q^k)).points + total L + 49761 + 149116*(d-1) ≤ (ones exponent).size*d
  rw [size_ones,show exponent=149197 by rfl]
  omega

theorem exit {S : Type} (J : Ternary.Tail S) (large : 131072 ≤ b)
    (pass : ¬ refuses b) (d : ℕ) :
    ∃ t, Runs (JetGate.program J) (.inl .one) (ones b).bits.tail [] []
      (timed t (Ternary.outcome J (ones b) false)) ∧ 4*(t+3) ≤ b^2 ∧
      Good (ones b) d (High.pair b) ∧ (b-4)/6 * orderOf (ones b:ZMod b) < b-1 ∧
      ¬ Index.Affordable b b := by
  have hb : b.Prime := not_not.mp (fun h => pass (.inl h))
  have gt := Nat.lt_size.mp (show 1 < (ones b).size by rw [size_ones];omega)
  obtain ⟨y,t,hr,sch,run⟩ := JetGate.route J (odd_ones hb.pos) (by omega)
  have miss := mt (hit_ones b).mp pass
  rw [Bool.eq_false_iff.mpr (mt hr.mp miss)] at run
  have cost := schedule_limit (by rw [size_ones];omega) sch
  rw [size_ones] at cost
  obtain ⟨ok,o⟩ := packets hb (by omega) d
  refine ⟨t,run,cost,ok,by rw [o];omega,?_⟩
  rintro ⟨c,e,f,paid⟩
  have := Index.slotCap (by omega) f paid
  omega

theorem reached {S : Type} (J : Ternary.Tail S) :
    ∃ t, Runs (JetGate.program J) (.inl .one) N.bits.tail [] []
      (timed t (Ternary.outcome J N false)) ∧ 4*(t+3) ≤ N.size^2 ∧
      ¬N.Prime ∧ Good N 1 (High.pair exponent) ∧ total (High.pair exponent)=36 ∧
      (∀ V, Good N 1 V → total V≤36) ∧ ¬Index.Affordable N.size exponent ∧
      (∀ d q k V, 0<d → Nat.Prime q → q^k ∣ N-1 → Good N d V →
        total (seed (q^k)::V) + 49761 + 149116*(d-1) ≤ N.size*d) := by
  obtain ⟨t,run,price,ok,_,cost⟩ := Jet.exit J (by decide : 131072 ≤ exponent) miss 1
  have w : N.size=exponent := size_ones _
  refine ⟨t,run,by rwa [w],counter.2.1,ok,by decide,?_,by rwa [w],?_⟩
  · exact (range (by decide : 1≤1) (by decide)).2.2
  · exact fun _ _ _ _ => deficit

end BitRace.OrbitEnd.Credit.High.Jet
