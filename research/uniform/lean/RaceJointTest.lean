import RaceJointGate

namespace BitRace.OrbitEnd.Joint

theorem seven : single 39367 3 2 17513 7 17267 55 true=true := by decide +kernel
theorem thirtySeven : single 39367 3 2 17513 37 2021 406 false=true := by decide +kernel
theorem fromSeven : Nat.Prime 39367 := singleSound seven
theorem fromThirtySeven : Nat.Prime 39367 := singleSound thirtySeven

theorem gaps : Credit.verify 39367 3 2 17513 [(7,17267)]=false ∧
    Credit.verify 39367 3 2 17513 [(37,2021)]=false ∧
    single 39367 3 2 17513 7 17267 55 false=false ∧
    Credit.total (ledger 27 7 55 true)=16 := by decide +kernel

#guard !single 39367 3 2 17513 7 17267 54 true
#guard !single 39367 3 2 17513 7 2 55 true
#guard !skip (55*379) 378 55 1
#guard !skip (433*379) 378 55 2

end BitRace.OrbitEnd.Joint
