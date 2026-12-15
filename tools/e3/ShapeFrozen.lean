import tools.e3.ShapeFront

/-! 冻结时钟与素数逐次信用。预览即拒时从输入到验证出口恰为 2b+3。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep

variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch
variable {J : Tail S} {P : OddPlan (NewFront S)}

theorem valid_of_miss (hP : Installed J P)
    (cover : ∀ p : ℕ, p.Prime → Odd p → ∃ z, (J.tree p).accept z = true)
    (sound : ∀ n : ℕ, Odd n → 1 < n → ¬ hit n → ∀ z, (J.tree n).accept z = true →
      n.Prime ∧ 0 < z.length ∧ z.length ≤ BitRace.budget n.size) : Valid P.plan.tree := by
  apply P.valid
  · intro p odd hp
    have o := Nat.odd_iff.mpr odd
    obtain ⟨z,a⟩ := cover p hp o
    obtain ⟨y,j,e,_,_,eq⟩ := hP.2.2 p o hp.one_lt
    have no := Bool.eq_false_iff.mpr (mt e.mp (fun hs => sound_hit hp.one_lt hs hp))
    exact ⟨z,by rw [eq,copy_ticks,no];exact a⟩
  · intro n odd z a
    have o := Nat.odd_iff.mpr odd
    by_cases small : n=1
    · subst n
      rw [hP.2.1.2 z] at a
      contradiction
    have big : 1 < n := by have := o.pos;omega
    obtain ⟨y,j,e,_,_,eq⟩ := hP.2.2 n o big
    rw [eq,copy_ticks] at a
    cases y with
    | true => simp [outcome,Tree.accept] at a
    | false => exact sound n o big (fun hit => Bool.false_ne_true (e.mpr hit)) z a

theorem charge (hP : Installed J P) (hp : n.Prime) (hn : Odd n) :
    ∃ j, Schedule n false j ∧ j ≤ rounds n.size ∧ ∀ R : ℚ,
      Tree.credit R (P.plan.tree n) = Tree.credit R (J.tree n) - (ticks n.size j+1 : ℕ) := by
  obtain ⟨y,j,e,lo,hi,eq⟩ := hP.2.2 n hn hp.one_lt
  have no := Bool.eq_false_iff.mpr (mt e.mp (fun hs => sound_hit hp.one_lt hs hp))
  refine ⟨j,no ▸ lo,hi,fun R => ?_⟩
  change Tree.credit R (P.wrapped n) = _
  rw [OddPlan.wrapped,ite_eq_left (Nat.odd_iff.mp hn),eq,no]
  rw [← timed_credit,timed_succ];rfl

theorem compiled (hP : Installed J P) (hn : Odd n) (large : 131072 ≤ n.size)
    (hit : hit n) {k : ℕ} (e : Addr (NewFront S ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (entry : e (active P.plan.start) = 0) :
    ∃ j, Schedule n true j ∧ j ≤ rounds n.size ∧ ∀ z : Bits,
      (P.plan.machine e).v n z = ticks n.size j+3 ∧
      (P.plan.machine e).v n z < CM.V n.size ∧
      BitRace.run k (compile e P.plan.K false) false n z (ticks n.size j+3) = some (false,[]) ∧
      BitRace.run k (compile e P.plan.K false) false n z (ticks n.size j+2) = none := by
  obtain ⟨j,lo,hi,ok⟩ := refuses hP hn large hit
  refine ⟨j,lo,hi,fun z => ?_⟩
  obtain ⟨ans,fee,_,lt⟩ := ok z
  refine ⟨fee,lt,?_⟩
  rw [P.plan.ver_fuel e entry,P.plan.ver_fuel e entry,fee,ans,
    ite_eq_left le_rfl,ite_eq_right (by omega : ¬ ticks n.size j+3 ≤ ticks n.size j+2)]
  exact ⟨rfl,rfl⟩


theorem direct (hP : Installed J P) (hn : Odd n) (large : 131072 ≤ n.size)
    (h : quick n = some true) :
    hit n ∧ ∀ z : Bits, (P.plan.tree n).accept z = false ∧
      (P.plan.tree n).time z+1 = 2*n.size+3 := by
  have gt := Nat.lt_size.mp (show 1 < n.size by omega)
  obtain ⟨y,j,e,r,_,eq⟩ := hP.2.2 n hn (by omega)
  rcases r with ⟨rfl,b⟩|⟨_,b,_⟩
  · have : y=true := Option.some.inj (b.symm.trans h)
    subst y
    refine ⟨e.mp rfl,fun z => ?_⟩
    simp only [OddPlan.plan,OddPlan.wrapped,Nat.odd_iff.mp hn,ite_true,eq,outcome,ticks,
      Tree.accept,Tree.time,timed_time,copy_ticks,Bool.false_and,true_and]
    omega
  · exact (by rw [h] at b;contradiction)

theorem pair_clock (hP : Installed J P) (big : 131070 ≤ g) (ne : g%Rad ≠ 255) :
    let n := 2^(g+1)+1
    ∀ z : Bits, (P.plan.tree n).accept z = false ∧ (P.plan.tree n).time z+1 = 2*n.size+3 := by
  have odd : Odd (2^(g+1)+1) := by rw [pow_succ'];exact ⟨_,rfl⟩
  have sz : 131072 ≤ (2^(g+1)+1 : ℕ).size := by
    have := Nat.lt_size.mpr (show 2^(g+1) ≤ 2^(g+1)+1 by omega)
    omega
  exact (direct hP odd sz (quick_pair (by unfold Rad;omega) ne)).2

end BitRace.Replay.Composite.ShapeTest
