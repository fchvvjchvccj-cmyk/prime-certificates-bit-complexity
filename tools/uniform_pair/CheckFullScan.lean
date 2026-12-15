import Conjectures.PrimeCertificates.UniformPairResearch.SingleAlgorithm

open UniformPair.Single

-- 强制走完共享选模、补充试除、完全幂检查和单模数同余分支。
-- 这两个例子在默认阈值下都能靠试除结束。
#guard select 131071 == 331 && select 1022117 == 409
#guard (131071 : ℕ).sqrt > 331 && (1022117 : ℕ).sqrt > 409
#guard trial 131071 1 331 && trial 1022117 1 409
#guard noPower 131071 && noPower 1022117
#guard !run 1022117 0
#guard run 131071 0
