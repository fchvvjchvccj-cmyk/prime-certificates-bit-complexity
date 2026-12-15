import RaceInlineCases

/-! 固定入口后精确计费。比较只限已完成各自上游检查的末段。 -/
namespace BitRace.OrbitEnd.Inline
open EF.Criterion

theorem extraTracks (K N : ℕ) :
    3*Hardware.bill K N=3*Mont.bill K N+(24*K+12)*N^2 := by
  rw [Hardware.price,Mont.bill_eq];ring

theorem gap (K N : ℕ) :
    3*Hardware.bill K N+2=Mont.bill K N+2+((56*K+28)*N^2+8*N) := by
  rw [Hardware.price,Mont.bill_eq];ring

theorem compareComplete (K N wide narrow : ℕ) :
    narrow+(Mont.bill K N+2)<wide+(3*Hardware.bill K N+2) ↔
      narrow<wide+((56*K+28)*N^2+8*N) := by
  rw [gap];omega

theorem fits {K N n : ℕ} (h : n.size+2≤K*N) : 4*n≤(2^K)^N := by
  have he := Nat.pow_le_pow_right (by decide : 0<2) h
  rw [pow_add] at he
  rw [←pow_mul]
  have := Nat.lt_size_self n
  omega

theorem numbers :
    3*Hardware.bill 16384 9+1=95554513 ∧ Mont.bill 16384 9+1=21234349 ∧
    (56*16384+28)*9^2+8*9=74320164 ∧
    (56*32+28)*3^2+8*3=16404 ∧
    3*Hardware.bill 32 3+1=21097 ∧ Mont.bill 32 3+1=4693 ∧
    17*LucasSweep.bill 16384 9=270740844 := by decide +kernel

theorem margin {n : ℕ} (h : n.size=131072) :
    4*n≤(2^16384)^9 ∧ Joint.depth n=17 ∧
    (3*Hardware.bill 16384 9+2<16*n.size^2/25) := by
  refine ⟨fits (by rw [h];decide),atWidth h,?_⟩
  rw [h];decide +kernel

end BitRace.OrbitEnd.Inline
