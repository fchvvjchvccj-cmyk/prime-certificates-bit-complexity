import tools.e3.StrideGuard

/-! 对齐统一重放编译器。命中时对任意验证串验证精确燃料，未命中保留后继义务。 -/
namespace BitRace.Replay.Composite.Stride

open Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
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
    ∃ j, 0 < j ∧ j ≤ rounds n.size ∧ ∀ R : ℚ,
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

theorem joint (hP : Aligned J P) (B M b : ℕ) (f : Octant.Target 16384) (hx : 0 < x) :
    ∃ h n r z, B < h ∧ b < n.size ∧ Liar h r n ∧ x.Coprime n ∧
      Dispatch.reached 16384 M n z ∧ Octant.pick f n z = true ∧ (value n z).Coprime n ∧
      (∀ k, 2 ≤ k → k ≤ B → Early.gate k n = false) ∧ detects n ∧
      ∀ c, (P.plan.tree n).accept c = false ∧ 2048*((P.plan.tree n).time c+1) ≤ n.size^2 ∧
        (P.plan.tree n).time c+1 < CM.V n.size := by
  obtain ⟨h,n,r,z,hi,sz,a,cp,live,pick,unit,no,hit⟩ := beyond B M b f hx
  obtain ⟨_,_,_,ok⟩ := rejects hP a.odd a.big hit
  exact ⟨h,n,r,z,hi,sz,a,cp,live,pick,unit,no,hit,
    fun c => ⟨(ok c).1,(ok c).2.2⟩⟩

end BitRace.Replay.Composite.Stride
