import RaceJointFinish
import RaceJointExamples

namespace BitRace.OrbitEnd.Joint
open PlusTrace

def short : Cert := ⟨27,17513,7,17267,55,true,[3,3,3],[7],.after (.right (.right .tip))⟩

def dual : Cert := ⟨54,21854,259,50,11395,false,[2,3,3,3],[7,37],plan⟩

def small : Cert := ⟨3,22066,259,50,517,false,[3],[7,37],plan⟩

def large : Cert := ⟨24461180928,87972146940575849463310,259,
  106219499826540945323278,6310984679425,false,
  List.replicate 25 2 ++ List.replicate 6 3,[7,37],plan⟩

def exampleN := 604462909855043753607169

set_option maxRecDepth 8000 in
theorem largeAccepted : large.run exampleN=true := by decide +kernel
theorem largePrime : Nat.Prime 604462909855043753607169 := Cert.sound largeAccepted
theorem dualAccepted : dual.run 39367=true ∧ small.run 39367=true := by decide +kernel

theorem measured : short.run 39367=true ∧ ticks short 39367=57 ∧ ticks small 39367=95 ∧
    ticks dual 39367=119 ∧ exampleN.size=80 ∧ depth exampleN=7 ∧
    Credit.total large.book=84 ∧ ticks large exampleN=421 := by decide +kernel

theorem primeFromShort : Nat.Prime 39367 := Cert.sound measured.1
#guard !({dual with x:=1}).run 39367
#guard !({dual with a:=17267}).run 39367
#guard !({dual with U:=[2,3]}).run 39367
#guard !({dual with L:=[259]}).run 39367
#guard (3:ZMod 9)≠0 && squares (3:ZMod 9) (depth 9)=0

end BitRace.OrbitEnd.Joint
