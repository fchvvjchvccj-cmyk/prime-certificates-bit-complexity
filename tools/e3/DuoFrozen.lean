import tools.e3.DuoRoute

/-! 对任意后继固定地址表并验证拒绝成本、最小燃料、素数接受与信用。 -/
namespace BitRace.Replay.Composite.DuoGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

theorem safe_length (big : 1 < n) (yes : rejects n) : ¬n.Prime := by
  unfold rejects at yes
  split at yes
  · rename_i h
    intro hp
    have a : (ones n.size).Prime := by rw [← h];exact hp
    rcases yes with bad | hit
    · exact not_prime (Nat.lt_size.mpr (show 2^1 ≤ n by omega)) bad a
    · exact safe (by by_contra bad; exact not_prime (Nat.lt_size.mpr (show 2^1 ≤ n by omega)) bad a) hit a
  · exact Ternary.safe yes

theorem schedule_limit (large : 131072 ≤ n.size) (h : schedule n j) :
    4*(j+3) ≤ n.size^2 := by
  unfold schedule at h
  split at h
  · obtain ⟨_,ok,rfl⟩ := h
    exact (Nat.mul_le_mul_left 4 (affordable ok)).trans (limit large)
  · obtain ⟨_,_,le,rfl⟩ := h
    have := Ternary.full_budget large le
    omega

def Installed (J : Ternary.Tail S) (P : OddPlan (Front S)) :=
  P.K = program J ∧ (P.start = .inl .one ∧ ∀ z, (P.tree 1).accept z = false) ∧
  ∀ n : ℕ, Odd n → 1 < n →
    ∃ y j, (y = true ↔ rejects n) ∧ schedule n j ∧
      P.tree n = timed j (Ternary.outcome J n y)

theorem insert_guard (J : Ternary.Tail S) : ∃ P : OddPlan (Front S), Installed J P := by
  have selectTree (n : ℕ) : ∃ T : Tree,
      (n%2=1 → Runs (program J) (.inl .one) n.bits.tail [] [] T) ∧ (n=1 → ∀ z, T.accept z = false) ∧
      (Odd n → 1 < n → ∃ y j, (y = true ↔ rejects n) ∧ schedule n j ∧
        T = timed j (Ternary.outcome J n y)) := by
    by_cases ho : Odd n
    · by_cases big : 1 < n
      · obtain ⟨y,j,eq,le,exec⟩ := route J ho big
        exact ⟨_,fun _ => exec,fun eq => (big.ne eq.symm).elim,fun _ _ => ⟨y,j,eq,le,rfl⟩⟩
      · have : n=1 := by have := ho.pos;omega
        subst n
        exact ⟨.tick (.tick (.halt false)),fun _ => .putA rfl (.read rfl (.halt rfl)),
          fun _ _ => rfl,fun _ lt => (lt.ne rfl).elim⟩
    · exact ⟨.halt false,fun h => (ho (Nat.odd_iff.mpr h)).elim,fun _ _ => rfl,fun h => (ho h).elim⟩
  choose T spec using selectTree
  exact ⟨⟨program J,.inl .one,T,fun n => (spec n).1⟩,rfl,⟨rfl,(spec 1).2.1 rfl⟩,fun n => (spec n).2.2⟩

theorem fixed_table [Fintype S] : Nonempty (Fintype (Front S ⊕ OddPlan.Extra)) :=
  ⟨inferInstance⟩

variable {J : Ternary.Tail S} {P : OddPlan (Front S)}

theorem fallback (hP : Installed J P) (hn : Odd n) (big : 1 < n) (miss : ¬ rejects n) :
    ∃ j, schedule n j ∧ ∀ z : Bits,
      (P.plan.tree n).accept z = (J.tree n).accept z ∧
      (P.plan.tree n).time z = (J.tree n).time z + j + 1 := by
  obtain ⟨y,j,e,hi,eq⟩ := hP.2.2 n hn big
  have no := Bool.eq_false_iff.mpr (mt e.mp miss)
  refine ⟨j,hi,fun z => ?_⟩
  simp only [OddPlan.plan,OddPlan.wrapped,Nat.odd_iff.mp hn,ite_true,eq,no,Ternary.outcome,
    Bool.false_eq_true,ite_false,Tree.accept,Tree.time,timed_time,Ternary.accept_ticks,and_self]

theorem unchanged (hP : Installed J P) (hp : n.Prime) (hn : Odd n) (z : Bits) :
    (P.plan.tree n).accept z = (J.tree n).accept z := by
  obtain ⟨_,_,a⟩ := fallback hP hn hp.one_lt (fun h => safe_length hp.one_lt h hp)
  exact (a z).1

theorem early (hP : Installed J P) (hn : Odd n) (large : 131072 ≤ n.size) (yes : rejects n) :
    ∃ j, schedule n j ∧ ∀ z : Bits,
      (P.plan.tree n).accept z = false ∧ (P.plan.tree n).time z+1 = j+3 ∧
      4*((P.plan.tree n).time z+1) ≤ n.size^2 ∧ (P.plan.tree n).time z+1 < CM.V n.size := by
  have gt := Nat.lt_size.mp (show 1 < n.size by omega)
  obtain ⟨y,j,e,hi,eq⟩ := hP.2.2 n hn (by omega)
  have lim := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
  have fee := schedule_limit large hi
  refine ⟨j,hi,fun z => ?_⟩
  simp only [OddPlan.plan,OddPlan.wrapped,Nat.odd_iff.mp hn,ite_true,eq,e.mpr yes,Ternary.outcome,
    Tree.accept,Tree.time,timed_time,Ternary.accept_ticks,Bool.false_and,true_and]
  omega

theorem valid_of_miss (hP : Installed J P)
    (cover : ∀ p : ℕ, p.Prime → Odd p → ∃ z, (J.tree p).accept z = true)
    (sound : ∀ n : ℕ, Odd n → 1 < n → ¬ rejects n → ∀ z, (J.tree n).accept z = true →
      n.Prime ∧ 0 < z.length ∧ z.length ≤ BitRace.budget n.size) : Valid P.plan.tree := by
  apply P.valid
  · intro p odd hp
    have o := Nat.odd_iff.mpr odd
    obtain ⟨z,a⟩ := cover p hp o
    obtain ⟨y,j,e,_,eq⟩ := hP.2.2 p o hp.one_lt
    have no := Bool.eq_false_iff.mpr (mt e.mp (fun hs => safe_length hp.one_lt hs hp))
    exact ⟨z,by rw [eq,Ternary.accept_ticks,no];exact a⟩
  · intro n odd z a
    have o := Nat.odd_iff.mpr odd
    by_cases small : n=1
    · subst n
      rw [hP.2.1.2 z] at a
      contradiction
    have big : 1 < n := by have := o.pos;omega
    obtain ⟨y,j,e,_,eq⟩ := hP.2.2 n o big
    rw [eq,Ternary.accept_ticks] at a
    cases y with
    | true => simp [Ternary.outcome,Tree.accept] at a
    | false => exact sound n o big (fun hit => Bool.false_ne_true (e.mpr hit)) z a

theorem charge (hP : Installed J P) (hp : n.Prime) (hn : Odd n) :
    ∃ j, schedule n j ∧ ∀ R : ℚ,
      Tree.credit R (P.plan.tree n) = Tree.credit R (J.tree n) - (j+1 : ℕ) := by
  obtain ⟨y,j,e,hi,eq⟩ := hP.2.2 n hn hp.one_lt
  have no := Bool.eq_false_iff.mpr (mt e.mp (fun hs => safe_length hp.one_lt hs hp))
  refine ⟨j,hi,fun R => ?_⟩
  change Tree.credit R (P.wrapped n) = _
  rw [OddPlan.wrapped,ite_eq_left (Nat.odd_iff.mp hn),eq,no]
  rw [← timed_credit,timed_succ];rfl

theorem compiled (hP : Installed J P) (hn : Odd n) (large : 131072 ≤ n.size)
    (hit : rejects n) {k : ℕ} (e : Addr (Front S ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (entry : e (active P.plan.start) = 0) :
    ∃ j, schedule n j ∧ ∀ z : Bits,
      (P.plan.machine e).v n z = j+3 ∧
      (P.plan.machine e).v n z < CM.V n.size ∧
      BitRace.run k (compile e P.plan.K false) false n z (j+3) = some (false,[]) ∧
      BitRace.run k (compile e P.plan.K false) false n z (j+2) = none := by
  obtain ⟨j,hi,ok⟩ := early hP hn large hit
  refine ⟨j,hi,fun z => ?_⟩
  obtain ⟨ans,fee,_,lt⟩ := ok z
  refine ⟨fee,lt,?_⟩
  rw [P.plan.ver_fuel e entry,P.plan.ver_fuel e entry,fee,ans,
    ite_eq_left le_rfl,ite_eq_right (by omega : ¬ j+3 ≤ j+2)]
  exact ⟨rfl,rfl⟩

end BitRace.Replay.Composite.DuoGate
