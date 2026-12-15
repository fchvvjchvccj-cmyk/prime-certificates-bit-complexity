import BitRace.Replay.BulkOut

/-! One charged sweep simultaneously advances all physical
slots. It retains the modulus, shifts y and moves both markers. -/
namespace BitRace.PowerClass.Parallel
open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit Shift.Packed
variable {K h : ℕ} [NeZero h]
variable {q : Control h K} {x y a : Vector h} {m : ℕ}

theorem exact_cell (hr : held q x y m a) (t : Vector h) (n r : ℕ) :
    let v := tick q (cell K x y t n m r)
    v.2 = cell K x (moved q y) (sumAt q a y t) n (q.2.2.2.1.toNat+2*m) (q.2.2.2.2.toNat+2*r) ∧
    moved v.1 (divide K y) = divide K (moved q y) ∧
    sumAt v.1 a (divide K y) (divide K t) = divide K (sumAt q a y t) := by
  dsimp only
  refine ⟨?_,?_,funext fun i => (arithmetic q x y t a n m r hr i).2⟩
  · apply Prod.ext
    · funext i
      apply Prod.ext
      · rfl
      apply Prod.ext
      · exact (Shift.Cyclic.push_digit _ _).1.symm
      exact Prod.ext (arithmetic q x y t a n m r hr i).1 rfl
    · change (MulDigit.digit K n,q.2.2.2.1,q.2.2.2.2) =
        (MulDigit.digit K n,decide ((q.2.2.2.1.toNat+2*m)%2=1),
          decide ((q.2.2.2.2.toNat+2*r)%2=1))
      rw [(mark _ _).1,(mark _ _).1]
  · funext i
    change y i%2^K+2^K*(y i/2^K) = ((q.2.2.1 i).val+2^K*y i)/2^K
    rw [Nat.mod_add_div,(Shift.Cyclic.push_digit _ _).2]

theorem pass (e : Code h K) (N : ℕ) (hr : held q x y m a) (t : Vector h) (n r : ℕ) :
    let v := walk (Parallel.rule e) q (Parallel.rows e N x y t n m r)
    v.2 = Parallel.rows e N x (moved q y) (sumAt q a y t) n
        (q.2.2.2.1.toNat+2*m) (q.2.2.2.2.toNat+2*r) ∧
      (v.1.2.2.2.2=true ↔ (q.2.2.2.2.toNat+2*r)/2^N%2=1) := by
  induction N generalizing q x y t n m r with
  | zero =>
    simp only [rows,walk,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Bool.toNat_lt _),Bool.toNat_eq_one,and_true]
  | succ N ih =>
    let z := tick q (cell K x y t n m r)
    have start : Parallel.rule e q (e (cell K x y t n m r))=(z.1,e z.2) := by
      simp [Parallel.rule,z]
    obtain ⟨row,move,add⟩ := exact_cell hr t n r
    have step : held z.1 (divide K x) (divide K y) (m/2) a := (read q x y t a n m r hr).1
    obtain ⟨out,finish⟩ := ih step (divide K t) (n/2^K) (r/2)
    have v : z.1.2.2.2.1.toNat+2*(m/2)=m := mark_in m
    have w : z.1.2.2.2.2.toNat+2*(r/2)=r := mark_in r
    rw [show moved z.1 (divide K y)=_ from move,show sumAt z.1 a _ _=_ from add,v,w] at out
    rw [w] at finish
    simp only [rows,walk,start]
    constructor
    · rw [out,show z.2=_ from row,(mark _ _).2,(mark _ _).2]
    · rw [pow_succ' 2,← Nat.div_div_eq_div_mul,(mark _ _).2]
      exact finish

end BitRace.PowerClass.Parallel
