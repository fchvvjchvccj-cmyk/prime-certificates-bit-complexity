import BitRace.Replay.GramPart
import BitRace.Replay.GramJoined

/-! Grow by one correlated row or by a connected triple. -/
namespace BitRace.Relations.Volume
open Matrix Finset
variable {I : Type} [Fintype I] [DecidableEq I] {G : Matrix I I ℝ}

def Nearby (G : Matrix I I ℝ) := ∀ a, ∃ b c, b ≠ a ∧ c ≠ a ∧ c ≠ b ∧
  1 ≤ (G a b)^2 ∧ (1 ≤ (G a c)^2 ∨ 1 ≤ (G b c)^2)

theorem bound (hp : G.PosDef) (diag : ∀ i, G i i = 3) (near : Nearby G) :
    G.det ≤ (14/5:ℝ)^Fintype.card I := by
  classical
  let ok (s : Finset I) := vol G s ≤ (14/5:ℝ)^s.card
  let P := univ.filter ok
  have ne : P.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [ok,initial]⟩⟩
  obtain ⟨s,mem,big⟩ := exists_max_image P Finset.card ne
  have good : vol G s ≤ (14/5:ℝ)^s.card := (mem_filter.mp mem).2
  have shut (x : I) (out : x ∉ s) (i : I) (inside : i ∈ s) (h : 1 ≤ (G i x)^2) : False := by
    have edge := (insert_bound hp diag out).2 ⟨i,inside,h⟩
    have better : ok (insert x s) := by
      unfold ok
      rw [card_insert_of_notMem out,pow_succ]
      exact edge.trans (mul_le_mul good (by norm_num) (by norm_num) (by positivity))
    have lim := big (insert x s) (mem_filter.mpr ⟨mem_univ _,better⟩)
    rw [card_insert_of_notMem out] at lim
    omega
  have all : s = univ := by
    apply eq_univ_of_forall
    intro a
    by_contra ha
    obtain ⟨b,c,ba,ca,cb,ab,ac⟩ := near a
    have sym := hp.isHermitian.isSymm
    have hb : b ∉ s := fun h => shut a ha b h (by rw [sym.apply a b];exact ab)
    have hc : c ∉ s := by
      intro h
      rcases ac with h₁|h₁
      · exact shut a ha c h (by rw [sym.apply a c];exact h₁)
      · exact shut b hb c h (by rw [sym.apply b c];exact h₁)
    have b' : b ∉ insert a s := by simp [ba,hb]
    have c' : c ∉ insert b (insert a s) := by simp [ca,cb,hc]
    have ea := (insert_bound hp diag ha).1
    have eb := (insert_bound hp diag b').2 ⟨a,mem_insert_self _ _,ab⟩
    have ec := (insert_bound hp diag c').2 (by
      rcases ac with h|h
      · exact ⟨a,by simp,h⟩
      · exact ⟨b,by simp,h⟩)
    have better : ok (insert c (insert b (insert a s))) := by
      unfold ok
      rw [card_insert_of_notMem c',card_insert_of_notMem b',card_insert_of_notMem ha,
        pow_succ,pow_succ,pow_succ]
      have h := positive hp s
      linarith only [ec,eb,ea,good,h]
    have lim := big _ (mem_filter.mpr ⟨mem_univ _,better⟩)
    rw [card_insert_of_notMem c',card_insert_of_notMem b',card_insert_of_notMem ha] at lim
    omega
  rwa [all,terminal,card_univ] at good

end BitRace.Relations.Volume
