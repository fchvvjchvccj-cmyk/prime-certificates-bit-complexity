import tools.e3.ProbeSplit
namespace BitRace.Probe
open Signed

theorem value (T n k : ℕ) : D (T:ZMod n) k=(runPair T n k).1 := by rw [checkPair]

theorem shortClear {A n : ℕ} (pa : 2<A) (bound : n<(A-1)^2) : Clear A n := by
  rintro d _ db sqd ⟨s,k,ss,eq⟩
  have lt : d<A-1 := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    omega
  have sd : s=1 ∨ s= -1 := by
    have h : (s-1)*(s+1)=0 := by linear_combination ss
    rcases mul_eq_zero.mp h with u|u <;> omega
  have b : (A:ℤ)*k≤ -(A:ℤ) ∨ k=0 ∨ (A:ℤ)≤(A:ℤ)*k := by
    rcases lt_trichotomy k 0 with h|h|h
    · left; nlinarith
    · exact Or.inr (Or.inl h)
    · right; right; nlinarith
  rcases sd with h|h <;> rw [h] at eq <;> rcases b with u|u|u
    <;> first | (subst k; simp at eq; omega) | (simp at eq; omega)

theorem example617 :
    D (25:ZMod 617) 11=381 ∧ D (381:ZMod 617) 14=0 ∧
    D (381:ZMod 617) 7=296 ∧ D (381:ZMod 617) 2=164 ∧
    D (25:ZMod 7) 2=0 ∧ Nat.gcd 623 77=7 := by decide +kernel

theorem prime617 : Nat.Prime 617 := by
  obtain ⟨co,hn⟩ := input (P:=8) (p:=7) (Q:=11) (n:=617) (s:=1) (by decide) (by decide)
  apply sound (j:=3) (p:=7) (h:=2) (a:=2) (Q:=11) (T:=25)
    (by decide) (by decide) (by decide) (by decide) co hn (by decide) (by decide)
    (by decide) (by decide) (shortClear (by decide) (by decide)) _ _
    (shortClear (by decide) (by decide))
  · rw [← compose]; decide +kernel
  · rw [← compose]; decide +kernel

theorem example5459 :
    D (8190:ZMod 5459) 105=2731 ∧ D (2731:ZMod 5459) 13=0 ∧
    D (8190:ZMod 13) 3=0 ∧ ¬Clear 52 5459 := by
  have a := value 8190 5459 105
  simp only [Nat.cast_ofNat] at a
  rw [a]
  refine ⟨?_,?_,?_,fun h => h 53 (by decide) (by decide) (by decide) ⟨1,1,by decide,by decide⟩⟩
  all_goals decide +kernel

end BitRace.Probe
