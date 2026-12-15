import HighFull

/-! 在双模筛的边界合数上，对十二种共同周期给出有限候选表和可达表。 -/
namespace BitRace.OrbitEnd.Credit.High.Table
open Replay.Composite ShapeTest.Power DuoGate

abbrev N := ones exponent
def small : ℕ → List ℕ
  | 2 | 4 => [5]
  | 3 | 9 => [7]
  | 5 => [11]
  | 6 | 12 => [5,7,13]
  | 8 => [5,17]
  | 10 => [5,11]
  | 11 => [23]
  | _ => []

def candidates (d : ℕ) := [2,3,exponent] ++ small d ++
  (if d=7 then [29] else if d=9 then [19,3061] else [])

def score : ℕ → ℕ
  | 1 | 7 => 36
  | 2 | 3 => 38
  | 4 => 40
  | 5 => 39
  | 6 => 46
  | 8 => 44
  | 9 => 38
  | 10 => 44
  | 11 => 40
  | 12 => 52
  | _ => 0

def top (d : ℕ) := score d + if d=9 then 11 else 0

theorem cover : ∀ j : Fin 12, pool N modulus (j.val+1) ∣
    (candidates (j.val+1)).prod^8 := by decide +kernel

theorem checks : ∀ j : Fin 12, let d := j.val+1
    ([2]++small d++[exponent]).Pairwise (· < ·) ∧
    (small d).all (filled N d) = true ∧
    total (offer N d exponent (small d)) = score d ∧
    ceiling N modulus d (candidates d) = top d := by decide +kernel

set_option maxRecDepth 8192 in
theorem primes : ∀ j : Fin 12, ∀ u ∈ candidates (j.val+1), u=exponent ∨ Nat.Prime u := by
  decide +kernel

variable {d : ℕ} {L : List Packet}

theorem prime_list (lo : 1≤d) (hi : d≤12) (u : ℕ) (hu : u ∈ candidates d) : u.Prime := by
  have t := primes ⟨d-1,by omega⟩
  simp only [Nat.sub_add_cancel lo] at t
  rcases t u hu with rfl | pr
  · exact exponent_prime
  exact pr

theorem range (lo : 1≤d) (hi : d≤12) :
    Good N d (offer N d exponent (small d)) ∧
    total (offer N d exponent (small d)) = score d ∧
    ∀ V, Good N d V → total V ≤ top d := by
  have a := checks ⟨d-1,by omega⟩
  have c := cover ⟨d-1,by omega⟩
  simp only [Nat.sub_add_cancel lo] at a c
  obtain ⟨s,f,l,u⟩ := a
  have pr := prime_list lo hi
  refine ⟨achievable exponent_prime (by decide) lo s
    (fun h m => pr h (by simp [candidates,m])) f,l,?_⟩
  intro V good
  rw [← u]
  exact bound (by decide +kernel : 1 ≤ N) lo sharp.2.1 counter.1 pr c good

theorem optimal (lo : 1≤d) (hi : d≤12) (ne : d≠9) :
    IsGreatest {s | ∃ V, Good N d V ∧ total V = s} (score d) := by
  obtain ⟨ok,val,cap⟩ := range lo hi
  refine ⟨⟨_,ok,val⟩,?_⟩
  rintro s ⟨V,hV,rfl⟩
  simpa [top,ne] using cap V hV

end BitRace.OrbitEnd.Credit.High.Table
