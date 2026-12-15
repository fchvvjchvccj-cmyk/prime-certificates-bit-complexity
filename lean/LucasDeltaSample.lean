import LucasDeltaEnd

namespace LucasDeltaSample
open LucasDeltaLift LucasDeltaEnd

/-! C=175=5²·7，旧全称条件因最小素因子 5 而失败。分支 6−1 不整除 M=7。 -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem sample : Nat.Prime 1399 := by
  have v : gate 0 2 1 6 1 (1 : ZMod 1399)=0 := by decide +kernel
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (by decide : 1399≠1)
  apply selected (s:=0) (k:=2) (t:=1) (m:=3) (P:=2) (a:=6) (b:=1)
    (by decide) (by decide) (by decide) (by decide) _ (by decide) (by decide)
    1 1 (by decide +kernel) hp d
  · rw [v,map_zero]
  intro e he de
  have eq := ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd e de).resolve_left (by omega)
  rw [eq];decide
end LucasDeltaSample
