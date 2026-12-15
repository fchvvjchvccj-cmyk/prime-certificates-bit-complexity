import RaceBatchProfile

/-! 回归测试覆盖两类错误，过长填充导致素数误拒，或把最大公因数为 n 的合数漏掉。 -/
namespace BitRace.PlusTrace.Batch.Audit

#print axioms Batch.val_join
#print axioms Batch.val_reduce
#print axioms Batch.len_reduce
#print axioms Batch.sweep_unit
#print axioms Batch.babies_unit
#print axioms Batch.check_iff
#print axioms Batch.cover
#print axioms Batch.exclude
#print axioms Batch.criterion
#print axioms Batch.window
#print axioms Batch.right
#print axioms Batch.all
#print axioms Batch.same
#print axioms Batch.exactBill
#print axioms Batch.both
#print axioms Batch.Gate.readout
#print axioms Batch.Gate.correct
#print axioms Batch.Gate.fast
#print axioms Batch.Gate.Core.accept
#print axioms Batch.Gate.Core.mass
#print axioms Batch.Gate.Core.full
#print axioms Batch.Gate.Core.immediate
#print axioms Batch.Gate.Core.frozen
#print axioms Batch.Gate.Core.missed
#print axioms Batch.Memory.bound
#print axioms Batch.Memory.missed

#print axioms Batch.Profile.cost
#print axioms Batch.Profile.plan
#print axioms Batch.Profile.necessary
#print axioms Batch.Profile.charged
#print axioms Batch.Profile.verifier
#print axioms Batch.Profile.clean
#print axioms Batch.Profile.retries

#guard (List.range 8192).all fun n =>
  test n == decide n.Prime &&
  Gate.answer (n.bits.foldl Cross.Read.advance (Cross.Read.init 1)) == Gate.direct n

#guard !check 13 6 1 && test 13
#guard Nat.gcd (product 143 6 1).val 143 = 143 ∧ test 143 = false
#guard Nat.gcd (product 169 6 1).val 169 = 13 ∧ test 169 = false

def report (n : ℕ) :=
  let e := height n.size
  let k := width n.size
  let f := fun i => sq n (off 6 i 1)
  let g := fun i => sq n (off 6 i (6-1))
  let h := fun j => sq n (center 6 k j)
  (k,bill f g h e,Nat.gcd (product n 6 e).val n,test n)

#eval [4483,8839,101203,15976747].map report
#guard [4483,8839,101203,15976747].all fun n => test n == decide n.Prime
#guard (List.range 768).all fun i =>
  let n := i+100000
  test n == decide n.Prime

end BitRace.PlusTrace.Batch.Audit
