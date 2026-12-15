import tools.e3.PowerSystem

/-! 同一张表的接受性、信用、时限和最小燃料。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride Early BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def power_Installed (J : Tail S) (P : OddPlan (Panel S)) :=
  P.K = Power.program J ∧ (P.start = .inl (.inl .one) ∧ ∀ z, (P.tree 1).accept z = false) ∧
  ∀ n : ℕ, Odd n → 1 < n →
    ∃ y j, (y = true ↔ Power.rejects n) ∧ j ≤ rounds n.size ∧
      P.tree n = timed (ticks n.size j) (outcome J n y)

theorem power_insert_guard (J : Tail S) : ∃ P : OddPlan (Panel S), power_Installed J P := by
  have selectTree (n : ℕ) : ∃ T : Tree,
      (n%2=1 → Runs (Power.program J) (.inl (.inl .one)) n.bits.tail [] [] T) ∧ (n=1 → ∀ z, T.accept z = false) ∧
      (Odd n → 1 < n → ∃ y j, (y = true ↔ Power.rejects n) ∧ j ≤ rounds n.size ∧
        T = timed (ticks n.size j) (outcome J n y)) := by
    by_cases ho : Odd n
    · by_cases big : 1 < n
      · obtain ⟨y,j,eq,le,exec⟩ := Power.runs J ho big
        exact ⟨_,fun _ => exec,fun eq => (big.ne eq.symm).elim,fun _ _ => ⟨y,j,eq,le,rfl⟩⟩
      · have : n=1 := by have := ho.pos;omega
        subst n
        exact ⟨.tick (.tick (.halt false)),fun _ => .putA rfl (.read rfl (.halt rfl)),
          fun _ _ => rfl,fun _ lt => (lt.ne rfl).elim⟩
    · exact ⟨.halt false,fun h => (ho (Nat.odd_iff.mpr h)).elim,fun _ _ => rfl,fun h => (ho h).elim⟩
  choose T spec using selectTree
  exact ⟨⟨Power.program J,.inl (.inl .one),T,fun n => (spec n).1⟩,rfl,⟨rfl,(spec 1).2.1 rfl⟩,fun n => (spec n).2.2⟩

theorem power_fixed_table [Fintype S] : Nonempty (Fintype (Panel S ⊕ OddPlan.Extra)) :=
  ⟨inferInstance⟩

variable {J : Tail S} {P : OddPlan (Panel S)}

theorem power_fallback (hP : power_Installed J P) (hn : Odd n) (big : 1 < n) (miss : ¬ Power.rejects n) :
    ∃ j, j ≤ rounds n.size ∧ ∀ z : Bits,
      (P.plan.tree n).accept z = (J.tree n).accept z ∧
      (P.plan.tree n).time z = (J.tree n).time z + ticks n.size j + 1 := by
  obtain ⟨y,j,e,hi,eq⟩ := hP.2.2 n hn big
  have no := Bool.eq_false_iff.mpr (mt e.mp miss)
  refine ⟨j,hi,fun z => ?_⟩
  simp only [OddPlan.plan,OddPlan.wrapped,Nat.odd_iff.mp hn,ite_true,eq,no,outcome,
    Bool.false_eq_true,ite_false,Tree.accept,Tree.time,timed_time,copy_ticks,and_self]

theorem power_unchanged (hP : power_Installed J P) (hp : n.Prime) (hn : Odd n) (z : Bits) :
    (P.plan.tree n).accept z = (J.tree n).accept z := by
  obtain ⟨_,_,a⟩ := power_fallback hP hn hp.one_lt (fun h => safe_test hp.one_lt h hp)
  exact (a z).1

theorem power_refuses (hP : power_Installed J P) (hn : Odd n) (large : 131072 ≤ n.size) (yes : Power.rejects n) :
    ∃ j, j ≤ rounds n.size ∧ ∀ z : Bits,
      (P.plan.tree n).accept z = false ∧ (P.plan.tree n).time z+1 = ticks n.size j+3 ∧
      2048*((P.plan.tree n).time z+1) ≤ n.size^2 ∧ (P.plan.tree n).time z+1 < CM.V n.size := by
  have gt := Nat.lt_size.mp (show 1 < n.size by omega)
  obtain ⟨y,j,e,hi,eq⟩ := hP.2.2 n hn (by omega)
  have lim := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
  have fee := bounded large hi
  refine ⟨j,hi,fun z => ?_⟩
  simp only [OddPlan.plan,OddPlan.wrapped,Nat.odd_iff.mp hn,ite_true,eq,e.mpr yes,outcome,
    Tree.accept,Tree.time,timed_time,copy_ticks,Bool.false_and,true_and]
  omega

theorem power_valid_of_miss (hP : power_Installed J P)
    (cover : ∀ p : ℕ, p.Prime → Odd p → ∃ z, (J.tree p).accept z = true)
    (sound : ∀ n : ℕ, Odd n → 1 < n → ¬ Power.rejects n → ∀ z, (J.tree n).accept z = true →
      n.Prime ∧ 0 < z.length ∧ z.length ≤ BitRace.budget n.size) : Valid P.plan.tree := by
  apply P.valid
  · intro p odd hp
    have o := Nat.odd_iff.mpr odd
    obtain ⟨z,a⟩ := cover p hp o
    obtain ⟨y,j,e,_,eq⟩ := hP.2.2 p o hp.one_lt
    have no := Bool.eq_false_iff.mpr (mt e.mp (fun hs => safe_test hp.one_lt hs hp))
    exact ⟨z,by rw [eq,copy_ticks,no];exact a⟩
  · intro n odd z a
    have o := Nat.odd_iff.mpr odd
    by_cases small : n=1
    · subst n
      rw [hP.2.1.2 z] at a
      contradiction
    have big : 1 < n := by have := o.pos;omega
    obtain ⟨y,j,e,_,eq⟩ := hP.2.2 n o big
    rw [eq,copy_ticks] at a
    cases y with
    | true => simp [outcome,Tree.accept] at a
    | false => exact sound n o big (fun hit => Bool.false_ne_true (e.mpr hit)) z a

theorem power_charge (hP : power_Installed J P) (hp : n.Prime) (hn : Odd n) :
    ∃ j, j ≤ rounds n.size ∧ ∀ R : ℚ,
      Tree.credit R (P.plan.tree n) = Tree.credit R (J.tree n) - (ticks n.size j+1 : ℕ) := by
  obtain ⟨y,j,e,hi,eq⟩ := hP.2.2 n hn hp.one_lt
  have no := Bool.eq_false_iff.mpr (mt e.mp (fun hs => safe_test hp.one_lt hs hp))
  refine ⟨j,hi,fun R => ?_⟩
  change Tree.credit R (P.wrapped n) = _
  rw [OddPlan.wrapped,ite_eq_left (Nat.odd_iff.mp hn),eq,no]
  rw [← timed_credit,timed_succ];rfl

theorem power_compiled (hP : power_Installed J P) (hn : Odd n) (large : 131072 ≤ n.size)
    (hit : Power.rejects n) {k : ℕ} (e : Addr (Panel S ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (entry : e (active P.plan.start) = 0) :
    ∃ j, j ≤ rounds n.size ∧ ∀ z : Bits,
      (P.plan.machine e).v n z = ticks n.size j+3 ∧
      (P.plan.machine e).v n z < CM.V n.size ∧
      BitRace.run k (compile e P.plan.K false) false n z (ticks n.size j+3) = some (false,[]) ∧
      BitRace.run k (compile e P.plan.K false) false n z (ticks n.size j+2) = none := by
  obtain ⟨j,hi,ok⟩ := power_refuses hP hn large hit
  refine ⟨j,hi,fun z => ?_⟩
  obtain ⟨ans,fee,_,lt⟩ := ok z
  refine ⟨fee,lt,?_⟩
  rw [P.plan.ver_fuel e entry,P.plan.ver_fuel e entry,fee,ans,
    ite_eq_left le_rfl,ite_eq_right (by omega : ¬ ticks n.size j+3 ≤ ticks n.size j+2)]
  exact ⟨rfl,rfl⟩

end BitRace.Replay.Composite.ShapeTest.Power
