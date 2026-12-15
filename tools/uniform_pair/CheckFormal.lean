import Conjectures.PrimeCertificates.UpperUniformPolynomialPair
open UniformPair
#print axioms Conjectures.PrimeCertificates.UpperUniformPolynomialPair
#print axioms Flow.uniform
#print axioms Single.shared_spec
#print axioms Single.select_long
#print axioms Single.test_iff
#print axioms Single.fastPow_eq
#print axioms Flow.unarySelect
#print axioms Flow.binSquare
#print axioms Flow.binTwist
#print axioms Flow.rows
#print axioms Flow.larger
#print axioms Many.polynomial
#guard (List.range 21).all fun n =>
  (List.range 32).all fun i =>
    let r := i+1
    (List.range 7).all fun b =>
      Single.shared n r b == (List.range (b^2)).all (fun j => n^(j+1)%r != 1%r)
#guard (List.range 8).all fun i =>
  let r := i+2
  (List.range (r+2)).all fun a =>
    [2,3,4,5,9,15,17,25].all fun n =>
      Single.check n r a == packedCheck n r a &&
      Single.fastPow n r a n == vecPow n (lin n r a 1) n
#guard Single.select 131071 == 331 && Single.select 1022117 == 409
