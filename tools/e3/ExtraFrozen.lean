import tools.e3.ExtraSystem

/-! 模 19 版本的完整入口。命中时对所有验证串给出精确停机时间。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep

variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch
variable {g' : ℕ}

def patch_Installed (J : Tail S) (P : OddPlan (Dual 18 S)) :=
  P.K = augmented 18 J ∧ (P.start = .inl (.inl .one) ∧ ∀ z, (P.tree 1).accept z = false) ∧
  ∀ n : ℕ, Odd n → 1 < n →
    ∃ y j, (y = true ↔ combinedHit 18 n) ∧ j ≤ rounds n.size ∧
      P.tree n = timed (ticks n.size j) (outcome J n y)

theorem patch_insert_guard (J : Tail S) : ∃ P : OddPlan (Dual 18 S), patch_Installed J P := by
  have selectTree (n : ℕ) : ∃ T : Tree,
      (n%2=1 → Runs (augmented 18 J) (.inl (.inl .one)) n.bits.tail [] [] T) ∧ (n=1 → ∀ z, T.accept z = false) ∧
      (Odd n → 1 < n → ∃ y j, (y = true ↔ combinedHit 18 n) ∧ j ≤ rounds n.size ∧
        T = timed (ticks n.size j) (outcome J n y)) := by
    by_cases ho : Odd n
    · by_cases big : 1 < n
      · obtain ⟨y,j,eq,le,exec⟩ := augmented_runs 18 J ho big
        exact ⟨_,fun _ => exec,fun eq => (big.ne eq.symm).elim,fun _ _ => ⟨y,j,eq,le,rfl⟩⟩
      · have : n=1 := by have := ho.pos;omega
        subst n
        exact ⟨.tick (.tick (.halt false)),fun _ => .putA rfl (.read rfl (.halt rfl)),
          fun _ _ => rfl,fun _ lt => (lt.ne rfl).elim⟩
    · exact ⟨.halt false,fun h => (ho (Nat.odd_iff.mpr h)).elim,fun _ _ => rfl,fun h => (ho h).elim⟩
  choose T spec using selectTree
  exact ⟨⟨augmented 18 J,.inl (.inl .one),T,fun n => (spec n).1⟩,rfl,⟨rfl,(spec 1).2.1 rfl⟩,fun n => (spec n).2.2⟩

theorem patch_fixed_table [Fintype S] : Nonempty (Fintype (Dual 18 S ⊕ OddPlan.Extra)) :=
  ⟨inferInstance⟩

variable {J : Tail S} {P : OddPlan (Dual 18 S)}

theorem patch_fallback (hP : patch_Installed J P) (hn : Odd n) (big : 1 < n) (miss : ¬ combinedHit 18 n) :
    ∃ j, j ≤ rounds n.size ∧ ∀ z : Bits,
      (P.plan.tree n).accept z = (J.tree n).accept z ∧
      (P.plan.tree n).time z = (J.tree n).time z + ticks n.size j + 1 := by
  obtain ⟨y,j,e,hi,eq⟩ := hP.2.2 n hn big
  have no := Bool.eq_false_iff.mpr (mt e.mp miss)
  refine ⟨j,hi,fun z => ?_⟩
  simp only [OddPlan.plan,OddPlan.wrapped,Nat.odd_iff.mp hn,ite_true,eq,no,outcome,
    Bool.false_eq_true,ite_false,Tree.accept,Tree.time,timed_time,copy_ticks,and_self]

theorem patch_unchanged (hP : patch_Installed J P) (hp : n.Prime) (hn : Odd n) (z : Bits) :
    (P.plan.tree n).accept z = (J.tree n).accept z := by
  obtain ⟨_,_,a⟩ := patch_fallback hP hn hp.one_lt (fun h => extra_sound (by decide : 0 < 18) (by decide) hp.one_lt h hp)
  exact (a z).1


theorem patch_refuses (hP : patch_Installed J P) (hn : Odd n) (large : 131072 ≤ n.size) (yes : combinedHit 18 n) :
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

theorem patch_valid_of_miss (hP : patch_Installed J P)
    (cover : ∀ p : ℕ, p.Prime → Odd p → ∃ z, (J.tree p).accept z = true)
    (sound : ∀ n : ℕ, Odd n → 1 < n → ¬ combinedHit 18 n → ∀ z, (J.tree n).accept z = true →
      n.Prime ∧ 0 < z.length ∧ z.length ≤ BitRace.budget n.size) : Valid P.plan.tree := by
  apply P.valid
  · intro p odd hp
    have o := Nat.odd_iff.mpr odd
    obtain ⟨z,a⟩ := cover p hp o
    obtain ⟨y,j,e,_,eq⟩ := hP.2.2 p o hp.one_lt
    have no := Bool.eq_false_iff.mpr (mt e.mp (fun hs => extra_sound (by decide : 0 < 18) (by decide) hp.one_lt hs hp))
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

theorem patch_charge (hP : patch_Installed J P) (hp : n.Prime) (hn : Odd n) :
    ∃ j, j ≤ rounds n.size ∧ ∀ R : ℚ,
      Tree.credit R (P.plan.tree n) = Tree.credit R (J.tree n) - (ticks n.size j+1 : ℕ) := by
  obtain ⟨y,j,e,hi,eq⟩ := hP.2.2 n hn hp.one_lt
  have no := Bool.eq_false_iff.mpr (mt e.mp (fun hs => extra_sound (by decide : 0 < 18) (by decide) hp.one_lt hs hp))
  refine ⟨j,hi,fun R => ?_⟩
  change Tree.credit R (P.wrapped n) = _
  rw [OddPlan.wrapped,ite_eq_left (Nat.odd_iff.mp hn),eq,no]
  rw [← timed_credit,timed_succ];rfl

theorem patch_compiled (hP : patch_Installed J P) (hn : Odd n) (large : 131072 ≤ n.size)
    (hit : combinedHit 18 n) {k : ℕ} (e : Addr (Dual 18 S ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (entry : e (active P.plan.start) = 0) :
    ∃ j, j ≤ rounds n.size ∧ ∀ z : Bits,
      (P.plan.machine e).v n z = ticks n.size j+3 ∧
      (P.plan.machine e).v n z < CM.V n.size ∧
      BitRace.run k (compile e P.plan.K false) false n z (ticks n.size j+3) = some (false,[]) ∧
      BitRace.run k (compile e P.plan.K false) false n z (ticks n.size j+2) = none := by
  obtain ⟨j,hi,ok⟩ := patch_refuses hP hn large hit
  refine ⟨j,hi,fun z => ?_⟩
  obtain ⟨ans,fee,_,lt⟩ := ok z
  refine ⟨fee,lt,?_⟩
  rw [P.plan.ver_fuel e entry,P.plan.ver_fuel e entry,fee,ans,
    ite_eq_left le_rfl,ite_eq_right (by omega : ¬ ticks n.size j+3 ≤ ticks n.size j+2)]
  exact ⟨rfl,rfl⟩




theorem resolved (hP : patch_Installed J P) (large : 131072 ≤ (triple k).size) :
    ¬ hit (triple k) ∧ combinedHit 18 (triple k) ∧
    ∀ z : Bits, (P.plan.tree (triple k)).accept z = false ∧
      2048*((P.plan.tree (triple k)).time z+1) ≤ (triple k).size^2 ∧
      (P.plan.tree (triple k)).time z+1 < CM.V (triple k).size := by
  have hk : 1 ≤ k := by
    by_contra! l
    have : k=0 := by omega
    rw [triple_size,this] at large
    exact (by decide : ¬131072 ≤ 2*gap 0+1) large
  obtain ⟨_,_,ok⟩ := patch_refuses hP (triple_odd k) large (catches k hk)
  exact ⟨escapes_test k,catches k hk,fun z => ⟨(ok z).1,(ok z).2.2⟩⟩

end BitRace.Replay.Composite.ShapeTest
