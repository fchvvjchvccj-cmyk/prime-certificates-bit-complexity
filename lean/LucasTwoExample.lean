import LucasTwoPrime

/-! 从范数和迹等式到素性的封闭实例，不调用外部素性测试。 -/
namespace LucasTwoExample
open LucasTwoPrime

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem sample : Nat.Prime 17310213343266618525358315567 := by
  apply sound (s:=1) (k:=14) (by decide) (by decide) (by decide)
    ⟨113941476238730,by decide⟩ (by decide)
    5373588029473822921231239563 13483098865083886242806189125
  · decide +kernel
  · decide +kernel
end LucasTwoExample
