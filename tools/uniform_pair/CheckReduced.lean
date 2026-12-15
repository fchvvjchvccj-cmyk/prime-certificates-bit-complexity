import Conjectures.PrimeCertificates.UniformPairResearch.Counts

open UniformPair.Reduced

#print axioms divides
#print axioms peaks_lcm
#print axioms quartic
#print axioms smaller
#print axioms checks_le
#print axioms shifts_enough
#print axioms mulRow_eq
#print axioms indices
#print axioms test_iff
#print axioms isPrime_spec
#print axioms agrees

-- 小输入会在试除阶段停机，另外直接调用内层函数覆盖同余分支。
#guard (List.range 501).all fun n => isPrime n == decide n.Prime
#guard [2,3,5,7,11,13,17,19,23].all fun n => scanPowers n 12 4
#guard [4,6,8,9,10,12,15,21,25,341,561,1105,1729].all fun n => !(scanPowers n 12 4)
#guard scanPowers 9 0 0 && scanPowers 9 12 13
#guard peak 64 2 == 64 && peak 63 2 == 32 && peak 63 3 == 27
#guard shifts 2 64 == 33 && shifts 4 64 == 64
#guard (List.range 8).all fun i =>
  let r := i+1
  (List.range r).all fun a =>
    [2,3,4,5,9,15,17,25].all fun n => rowCheck n r a == UniformPair.check n r a
