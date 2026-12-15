import RaceJointVerify
import RaceJointTest

namespace BitRace.OrbitEnd.Joint
open PlusTrace

def plan : Tree :=
  .fork (.left (.fork (.left (.left (.left (.right (.right .tip))))) (.left (.right .tip))))
    (.right .tip)

def separate (L : List ℕ) := (L.map fun j => 2*j.size-1).sum

theorem count : plan.keys 1=[259,37,7] ∧ plan.products+1=25 ∧
    separate [259,37,7]=33 ∧ separate [37,7]=16 := by decide +kernel

theorem common : verify 39367 3 0 22066 259 50 517 false [7,37] plan=true := by decide +kernel

theorem commonPrime : Nat.Prime 39367 := sound common

theorem weakAnchor : Credit.verify 39367 3 0 22066 [(7,17267),(37,2021)]=false ∧
    Credit.total (ledger 3 259 517 false)=18 ∧
    single 39367 3 0 22066 7 17267 13 false=false ∧
    single 39367 3 0 22066 37 2021 73 false=false := by decide +kernel

theorem duplicate : shared 39367 259 17267 [7,37] plan=false ∧
    shared 39367 259 2021 [7,37] plan=false ∧
    shared 39367 259 50 [37,7] plan=false ∧
    shared 39367 259 50 [7] plan=false := by decide +kernel

def zeroDivisor := ((pair (34:ZMod 899) 3).1-2)*((pair (34:ZMod 899) 5).1-2)

theorem nonzeroInsufficient : (pair (34:ZMod 899) 15).1=2 ∧
    Nat.Coprime (34-2) 899 ∧ zeroDivisor.val=696 ∧ Nat.gcd zeroDivisor.val 899=29 ∧
    acceptValues (n:=899) [2,(pair 34 3).1,(pair 34 5).1]=false := by decide +kernel

end BitRace.OrbitEnd.Joint
