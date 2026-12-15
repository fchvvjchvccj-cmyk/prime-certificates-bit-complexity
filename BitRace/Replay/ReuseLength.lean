import BitRace.ReuseOrder

/-! Even without a final annihilation test, at least one exponent
request on a successful path is large. This is an arithmetic constraint,
not a lower bound on unrestricted two-stack programs. -/
namespace BitRace.ShortOrder.Prefix.Reuse
open EF.Criterion EF.Criterion.LargeOrder

variable {n a e f q : ℕ} {l : List ℕ} {auth : ℕ → Bool}

def Large (n : ℕ) (r : Report) : Prop := ∃ d ∈ r.powers, n-1 ≤ d^2

private theorem needed (hn : 1 < n) (h : (scan auth n a l e 1 1 true).yes = true) :
    Long n e := by
  have low : ¬ Long n 1 := fun h => by have := long_enough h; simp at this;omega
  by_contra he
  rw [scan.eq_def,ite_eq_right (by decide : (1:ℕ) ≠ 0),ite_eq_right low,ite_eq_right he] at h
  contradiction

private theorem first_pair {q v : ℕ} {r : Unit → Report}
    (hn : 5 ≤ n) (rep : e*q=n-1)
    (ok : (retain auth n q v false r).yes = true) :
    Large n (withPower e (retain auth n q v false r)) := by
  by_cases big : n-1 ≤ e^2
  · exact ⟨e,List.mem_cons_self,big⟩
  have lt : e < q := by
    by_contra! h
    have le := Nat.mul_le_mul_left e h
    rw [rep,← sq] at le
    contradiction
  have ne : q ≠ 2 := by
    rintro rfl
    omega
  have aut := ((retain_iff _ _ _ _ _ _).mp ok).1.resolve_left ne
  refine ⟨q,?_,?_⟩
  · simp [retain,ne,aut,withCheck,withPower]
  · rw [← rep,sq]
    exact Nat.mul_le_mul_right q lt.le

theorem large_request (hn : 5 ≤ n) (yes : (test auth n a l).yes = true) :
    Large n (test auth n a l) := by
  have low : ¬ Long n 1 := fun h => by have := long_enough h; simp at this;omega
  rw [test] at yes ⊢
  split at yes
  case isFalse => contradiction
  next range =>
    rw [ite_eq_left range]
    cases l with
    | nil =>
      rw [scan,ite_eq_right (by decide : (1:ℕ) ≠ 0),ite_eq_right low] at yes
      split at yes <;> contradiction
    | cons q l =>
      rw [scan,ite_eq_right (by decide : (1:ℕ) ≠ 0),ite_eq_right low] at yes ⊢
      by_cases long : Long n (n-1)
      case neg => simp [long,reject] at yes
      rw [ite_eq_left long] at yes ⊢
      by_cases ok : 2 ≤ q ∧ q ∣ n-1 ∧ 1 ∣ (n-1)/q
      case neg => rw [ite_eq_right ok] at yes; contradiction
      have nd : ¬ q ∣ 1 := fun dv => by have := Nat.dvd_one.mp dv;omega
      simp only [ite_eq_left ok,ite_eq_right nd,Binary.value] at yes ⊢
      by_cases hit : a^((n-1)/q)%n=1
      · rw [ite_eq_left hit] at yes ⊢
        have le := long_enough (needed (n := n) (a := a) (l := l) (e := (n-1)/q)
          (auth := auth) (by omega) yes)
        exact ⟨_,List.mem_cons_self,by omega⟩
      · rw [ite_eq_right hit] at yes ⊢
        exact first_pair hn (Nat.div_mul_cancel ok.2.1) yes

end BitRace.ShortOrder.Prefix.Reuse
