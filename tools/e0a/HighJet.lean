import HighBlocks
import HighOrder

/-! 新边界样例的候选模数，只有模三十七的轨道不能直接由满阶或位长推出。 -/
namespace BitRace.OrbitEnd.Credit.High.Jet
open Replay.Composite ShapeTest.Power JetGate

def small : ℕ → List ℕ
  | 5 | 10 => [11]
  | 8 => [17]
  | 9 => [19]
  | 11 => [23]
  | _ => []

def candidates (d : ℕ) := [2,3,5,exponent] ++ small d ++ match d with
  | 3 | 9 => [7,13]
  | 6 | 12 => [7,13,37]
  | 7 => [43,71]
  | _ => []

def score : ℕ → ℕ
  | 5 => 39
  | 8 | 9 | 11 => 40
  | 10 => 42
  | _ => 36

def top (d : ℕ) := score d + if d=6 then 5 else if d=12 then 10 else 0

theorem cover : ∀ j : Fin 12, pool N modulus (j.val+1) ∣
    (candidates (j.val+1)).prod^10 := by decide +kernel

theorem checks : ∀ j : Fin 12, let d := j.val+1
    ([2]++small d++[exponent]).Pairwise (· < ·) ∧
    (small d).all (filled N d) = true ∧
    total (offer N d exponent (small d)) = score d ∧
    ceiling N modulus d (candidates d) = top d ∧
    (∀ u ∈ candidates d, u=exponent ∨ Nat.Prime u) := by decide +kernel

variable {d : ℕ} {L : List Packet}

theorem possible (lo : 1≤d) (hi : d≤12) (ok : Good N d L) :
    L.map Packet.h ⊆ candidates d := by
  have a := checks ⟨d-1,by omega⟩
  have c := cover ⟨d-1,by omega⟩
  simp only [Nat.sub_add_cancel lo] at a c
  apply subset (by decide +kernel : 1≤N) lo sharp.2.1 counter.1 _ c ok
  intro h m
  rcases a.2.2.2.2 h m with rfl | pr
  · exact exponent_prime
  exact pr

theorem range (lo : 1≤d) (hi : d≤12) :
    Good N d (offer N d exponent (small d)) ∧
    total (offer N d exponent (small d)) = score d ∧
    ∀ V, Good N d V → total V ≤ top d := by
  have a := checks ⟨d-1,by omega⟩
  simp only [Nat.sub_add_cancel lo] at a
  obtain ⟨s,f,l,u,pr⟩ := a
  refine ⟨achievable exponent_prime (by decide) lo s ?_ f,l,?_⟩
  · intro h m
    rcases pr h (by simp [candidates,m]) with rfl | prime
    · exact exponent_prime
    exact prime
  intro V good
  rw [← u]
  exact withList (by decide +kernel : 1 ≤ N) lo sharp.2.1 counter.1 good (possible lo hi good)

theorem optimal (lo : 1≤d) (hi : d≤12) (ne : d≠6) (ne' : d≠12) :
    IsGreatest {s | ∃ V, Good N d V ∧ total V = s} (score d) := by
  obtain ⟨ok,val,cap⟩ := range lo hi
  refine ⟨⟨_,ok,val⟩,?_⟩
  rintro s ⟨V,hV,rfl⟩
  simpa [top,ne,ne'] using cap V hV

theorem orderN : IsPrimitiveRoot (N:ZMod 37) 12 := by
  rw [show (N:ZMod 37)=14 by decide +kernel,IsPrimitiveRoot.iff (by decide)]
  exact ⟨by decide,by intro i lo hi; interval_cases i <;> decide⟩

end BitRace.OrbitEnd.Credit.High.Jet
