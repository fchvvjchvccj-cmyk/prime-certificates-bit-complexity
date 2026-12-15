import Conjectures.PrimeCertificates.UniformPairResearch.SingleCounts

open UniformPair.Single

#print axioms babies_spec
#print axioms giants_spec
#print axioms blocks_iff
#print axioms shared_spec
#print axioms distinct
#print axioms exists_long
#print axioms select_bounds
#print axioms select_long
#print axioms good_cofactor
#print axioms point_bounds
#print axioms balanced_bound
#print axioms values_injective
#print axioms prime_of_rows
#print axioms test_iff
#print axioms accumulate_eq
#print axioms square_sum
#print axioms line_eq
#print axioms square_eq
#print axioms twist_eq
#print axioms fastPow_eq
#print axioms run_spec
#print axioms isPrime_spec
#print axioms agrees
#print axioms agrees_original
#print axioms table_size
#print axioms sharedMuls_le
#print axioms searchBudget_le
#print axioms checks_sq_le
#print axioms squareMuls_eq

-- 逐项直接取幂只用作独立对照，覆盖零步、模一、非互素及临界阶。
#guard (List.range 21).all fun n =>
  (List.range 32).all fun i =>
    let r := i+1
    (List.range 7).all fun b =>
      shared n r b == (List.range (b^2)).all (fun j => n^(j+1)%r != 1%r)
#guard shared 2 17 2 && !shared 2 17 3 && !shared 2 5 2
#guard shared 2 13 3 && sharedMuls 2 13 3 == 5
#guard shared 6 12 9 && sharedMuls 6 12 9 == 0
#guard (List.range 501).all fun n =>
  isPrime n == decide n.Prime && run n 0 == isPrime n && run n 3 == isPrime n
#guard [2,3,5,7,11,13,17,19,23].all fun n => rowTest n 11
#guard [4,6,8,9,10,12,15,21,25,341,561,1105,1729].all fun n => !(rowTest n 11)
#guard (List.range 8).all fun i =>
  let r := i+2
  (List.range (r+2)).all fun a =>
    [2,3,4,5,9,15,17,25].all fun n =>
      check n r a == UniformPair.Reduced.rowCheck n r a &&
      fastPow n r a n == UniformPair.vecPow n (UniformPair.lin n r a 1) n
#guard (List.range 21).all fun r => 2*squareMuls r == r^2+r
#guard run (317*317) 1 == false && !noPower (317*317) && noPower (317*313)
#guard select (2^61-1) == 3733 && select (2^127-1) == 16141
