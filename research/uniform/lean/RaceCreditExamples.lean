import RaceCreditBundle

/-! 小样例只由新验收定理推出素性。第一个需要双方的贡献，
    第二个还依赖次高位的额外贡献。 -/
namespace BitRace.OrbitEnd.Credit

theorem first : verify 1033 2 2 802 [(47,12)]=true := by decide +kernel
theorem firstPrime : Nat.Prime 1033 := sound first

theorem second : verify 39367 3 2 17513 [(7,17267),(37,2021)]=true := by decide +kernel
theorem secondPrime : Nat.Prime 39367 := sound second

def nine : List ℕ := [2,3,5,7,19,37,41,73,127,137,229,349,421]

theorem ninth : gate 821 9 nine=true ∧ total (select 821 9 nine)=99 ∧
    821^9%19=1 ∧ 821^3%19≠1 := by decide +kernel

def stats (n d : ℕ) (L : List Packet) :=
  (total L,(tape L).length,cost L,clock d 1 (tape L) n.bits,time d L n.bits)

#eval stats 1033 1 (bundle 2 2 [(47,12)])
#eval stats 39367 1 (bundle 3 2 [(7,17267),(37,2021)])
#eval stats 821 9 (select 821 9 nine)
#eval stats 49 1 (select 49 1 [2,3])
#guard !verify 1033 2 2 1 [(47,12)]
#guard !verify 1033 2 2 802 [(47,2)]
#guard !verify 1033 2 2 802 [(47,12),(47,12)]
#guard !verify 39367 3 2 17513 [(37,2021),(7,17267)]
#guard !verify 39367 3 2 17513 [(7,17267)]
#guard !gate 49 1 [2,2,3]
#guard !gate 49 1 [2,3]
#guard total (select 49 1 [2,2,3]) ≥ Nat.size 49
#guard gate 821 1 nine

def higher : List ℕ := [19,37,181,541,937,1279,2677,3637,6373]

theorem strictGain : gate 6997 9 higher=true ∧ gate 6997 1 higher=false ∧
    gate 6997 3 higher=false ∧ total (select 6997 9 higher)=124 ∧
    total (select 6997 3 higher)=34 ∧ total (select 6997 1 higher)=0 ∧
    6997^9%19=1 ∧ 6997^3%19≠1 := by decide +kernel

#eval stats 6997 9 (select 6997 9 higher)

end BitRace.OrbitEnd.Credit
