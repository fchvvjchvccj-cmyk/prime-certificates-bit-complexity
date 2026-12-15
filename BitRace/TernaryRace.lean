import BitRace.Replay.TriFastAll
import BitRace.Replay.TriPast

/-! The ternary branch reaches the frozen code. A miss keeps the full continuation cost. Adapted from the joint repository at R0010,
StrideFrozen under tools/e3. -/
namespace BitRace.Replay.Composite.Ternary
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open Finset
variable {n p m b r s x h k g t j i : ℕ} {gs : List ℕ}
variable {xs : Rows} {w : Bits} {flag : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

variable {J : Tail S} {P : OddPlan (Front S)}

theorem transfer (hP : Aligned J P)
    (cover : ∀ p : ℕ, p.Prime → Odd p → ∃ z, (J.tree p).accept z = true)
    (sound : ∀ n : ℕ, Odd n → 1 < n → ¬ detects n → ∀ z, (J.tree n).accept z = true →
      n.Prime ∧ 0 < z.length ∧ z.length ≤ BitRace.budget n.size) : Valid P.plan.tree := by
  apply P.valid
  · intro p odd hp
    have o := Nat.odd_iff.mpr odd
    obtain ⟨z,a⟩ := cover p hp o
    obtain ⟨y,j,e,_,_,eq⟩ := hP.2.2 p o hp.one_lt
    have no := Bool.eq_false_iff.mpr (mt e.mp (fun hit => safe hit hp))
    exact ⟨z,by rw [eq,accept_ticks,no];exact a⟩
  · intro n odd z a
    have o := Nat.odd_iff.mpr odd
    by_cases small : n=1
    · subst n
      rw [hP.2.1.2 z] at a
      contradiction
    have big : 1 < n := by have := o.pos;omega
    obtain ⟨y,j,e,_,_,eq⟩ := hP.2.2 n o big
    rw [eq,accept_ticks] at a
    cases y with
    | true => simp [outcome,Tree.accept] at a
    | false => exact sound n o big (fun hit => Bool.false_ne_true (e.mpr hit)) z a

theorem prime_credit (hP : Aligned J P) (hp : n.Prime) (hn : Odd n) :
    ∃ j, (0 < j ↔ near n) ∧ j ≤ rounds n.size ∧ ∀ R : ℚ,
      Tree.credit R (P.plan.tree n) = Tree.credit R (J.tree n) - (label n.size j+1 : ℕ) := by
  obtain ⟨y,j,e,lo,hi,eq⟩ := hP.2.2 n hn hp.one_lt
  have no := Bool.eq_false_iff.mpr (mt e.mp (fun hit => safe hit hp))
  refine ⟨j,lo,hi,fun R => ?_⟩
  change Tree.credit R (P.wrapped n) = _
  rw [OddPlan.wrapped,ite_eq_left (Nat.odd_iff.mp hn),eq,no]
  rw [← timed_credit,timed_succ];rfl

theorem frozen_hit (hP : Aligned J P) (hn : Odd n) (large : 131072 ≤ n.size)
    (hit : detects n) {k : ℕ} (e : Addr (Front S ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (entry : e (active P.plan.start) = 0) :
    ∃ j, 0 < j ∧ j ≤ rounds n.size ∧ ∀ z : Bits,
      (P.plan.machine e).v n z = label n.size j+3 ∧
      (P.plan.machine e).v n z < CM.V n.size ∧
      BitRace.run k (compile e P.plan.K false) false n z (label n.size j+3) = some (false,[]) ∧
      BitRace.run k (compile e P.plan.K false) false n z (label n.size j+2) = none := by
  obtain ⟨j,lo,hi,ok⟩ := rejects hP hn large hit
  refine ⟨j,lo,hi,fun z => ?_⟩
  obtain ⟨ans,fee,_,lt⟩ := ok z
  refine ⟨fee,lt,?_⟩
  rw [P.plan.ver_fuel e entry,P.plan.ver_fuel e entry,fee,ans,
    ite_eq_left le_rfl,ite_eq_right (by omega : ¬ label n.size j+3 ≤ label n.size j+2)]
  exact ⟨rfl,rfl⟩


theorem family {B : ℕ} (hP : Aligned J P)
    (e : Addr (Front S ⊕ OddPlan.Extra) ≃ Fin (k+1)) (entry : e (active P.plan.start) = 0) :
    ∃ i, let n := Changing.number i
         B < n.size ∧ 131072 ≤ n.size ∧ Odd n ∧ ¬ n.Prime ∧
         ∃ j, 0 < j ∧ j ≤ rounds n.size ∧ ∀ z : Bits,
           (P.plan.machine e).v n z = label n.size j+3 ∧
           (P.plan.machine e).v n z < CM.V n.size ∧
           BitRace.run k (compile e P.plan.K false) false n z (label n.size j+3) = some (false,[]) ∧
           BitRace.run k (compile e P.plan.K false) false n z (label n.size j+2) = none := by
  obtain ⟨i,size,hit,comp⟩ := Changing.unbounded (max B 131072)
  have large := (le_max_right B 131072).trans size.le
  exact ⟨i,(le_max_left _ _).trans_lt size,large,exact_odd hit,comp,
    frozen_hit hP (exact_odd hit) large hit e entry⟩

end BitRace.Replay.Composite.Ternary


/-! Exact bypass time and composition of the ternary branch
with any sound continuation on all other odd inputs. -/
namespace BitRace.Replay.Composite.Ternary
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
variable {S : Type} {n b j k : ℕ} {J : Tail S} {P : OddPlan (Front S)}

theorem skip (hP : Aligned J P) (hn : Odd n) (big : 1 < n) (ordinary : ¬ near n) :
    ∀ z : Bits, (P.plan.tree n).accept z=(J.tree n).accept z ∧
      (P.plan.tree n).time z = (J.tree n).time z + 2*n.size + 1 := by
  obtain ⟨d,when',_,ok⟩ := pass hP hn big (mt counted ordinary)
  have no : d=0 := Nat.eq_zero_of_not_pos (mt when'.mp ordinary)
  simpa [no,label] using ok

theorem moving_family (hP : Aligned J P) (large : 131072 ≤ (Changing.number k).size)
    (hk : 0 < k) :
    ∃ j, 0 < j ∧ j ≤ rounds (Changing.number k).size ∧ ∀ z : Bits,
      (P.plan.tree (Changing.number k)).accept z=false ∧
        (P.plan.tree (Changing.number k)).time z+1 < CM.V (Changing.number k).size := by
  have hit := Changing.caught hk
  obtain ⟨j,lo,hi,all⟩ := rejects hP (exact_odd hit) large hit
  exact ⟨j,lo,hi,fun z => ⟨(all z).1,(all z).2.2.2⟩⟩

theorem fixed_family (hP : Aligned J P) (large : 131072 ≤ (triple k).size) :
    ∃ j, 0 < j ∧ j ≤ rounds (triple k).size ∧ ∀ z : Bits,
      (P.plan.tree (triple k)).accept z=false ∧
        (P.plan.tree (triple k)).time z+1 < CM.V (triple k).size := by
  have hit := fixed_gaps k
  obtain ⟨j,lo,hi,all⟩ := rejects hP (exact_odd hit) large hit
  exact ⟨j,lo,hi,fun z => ⟨(all z).1,(all z).2.2.2⟩⟩

theorem maximum (lo : 0 < j) (hi : j ≤ rounds 131072) :
    label 131072 j + 3 ≤ 4456432 := by
  rw [large_samples.1] at hi
  interval_cases j <;> decide

theorem edge_bypass : ¬ detects 73 := by
  rw [← Changing.edge.1]
  exact Changing.edge.2

end BitRace.Replay.Composite.Ternary
