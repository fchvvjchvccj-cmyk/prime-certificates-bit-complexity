import BitRace.Replay.FocusDeadline

/-! 一张表、一棵选择树。含被覆盖的随机位，全部失败重试，尾位和缺位。 -/

namespace BitRace.Focus
open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Dispatch Marked.MontGuard
variable {K n p M b : ℕ} {S : Type} {w : ℕ → ℕ} {F : Rewrite K} {z : Bits}
    {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

namespace Engine
open Handoff
variable {A : Type} {P : Plan A} {fee : ℕ → ℕ} {a c : ℕ}
    {T : Engine e d F M w S}


def Lengths (w : ℕ → ℕ) : Prop := ∀ b, 0 < w b ∧ w b ≤ budget b

theorem Timed.valid (h : T.Timed fee P) (start : 1 ≤ M) (sizes : Lengths w)
    (safe : T.Safe) (rate : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Good p (2*p.size)) :
    Valid P.tree := by
  constructor
  · intro p hp
    by_cases tiny : p.size < M
    · let z := List.replicate (w p.size) false
      have len : z.length = w p.size := List.length_replicate
      refine ⟨z,(h.accepts p z len).trans ?_⟩
      rw [answer,ite_eq_left tiny,decide_eq_true hp]
    have big := not_lt.mp tiny
    have rel := h.rate big (rate p hp big)
    by_contra! none
    have empty : (P.tree p).good = ∅ := by
      ext z
      simp [Tree.good,none]
    rw [Tree.mass,empty,Finset.sum_empty,sub_zero,mul_one] at rel
    have le : 1 ≤ 2*p.size := by omega
    exact rel.not_ge (by exact_mod_cast le)
  · intro n z yes
    have len := (h.leaf n z).mp (Tree.accepted_leaf yes)
    have hit := (h.accepts n z len).symm.trans yes
    refine ⟨?_,(sizes n.size).1.trans_eq len.symm,len.trans_le (sizes n.size).2⟩
    rcases lt_or_ge n.size M with tiny|large
    · rw [answer,ite_eq_left tiny] at hit
      exact of_decide_eq_true hit
    obtain ⟨en,ok⟩ := (T.yes_iff large len).mp hit
    exact safe n z en ok

theorem Timed.frozen [Fintype A] (h : T.Timed fee P) (start : 1 ≤ M)
    (sizes : Lengths w) (cap : Fits F M w) (rent : Fixed K M w fee) (safe : T.Safe)
    (rate : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Good p (2*p.size))
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due fee p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due fee n c) : D3.Frozen := by
  have valid := h.valid start sizes safe rate
  obtain ⟨k,e',entry⟩ := Replay.addresses P.start
  let Q := P.candidate e' entry valid
  have gen : EF.GeneratorJob Q := by
    refine ⟨max M (245+2*a),fun b hb => (P.generator_iff e' entry valid b).mpr ?_⟩
    intro p hp eq
    subst b
    exact h.pays rent cap (by omega) (by omega) (rate p hp (by omega)) (e2 p hp (by omega))
  have prime : E2 Q.M a :=
    ⟨M,fun p hp big z _ _ => h.bound rent big (e2 p hp big) z⟩
  have nonprime : E3 Q.M c :=
    ⟨M,fun n hn big z _ => h.bound rent big (e3 n hn big) z⟩
  apply frozen_of_E2_E3_F Q (T := P.tree) (c := 0) (fun _ _ => ⟨rfl,rfl⟩) prime nonprime
  obtain ⟨i,g⟩ := gen
  refine ⟨i,fun p hp hs => ?_⟩
  simpa using ((Integration.generatorBound_iff Q.M p.size).mp
    ((EF.generateAt_iff Q p.size).mp (g p.size hs)) p hp rfl).le

end Engine
end BitRace.Focus
