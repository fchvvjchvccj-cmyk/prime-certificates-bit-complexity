import BitRace.Replay.CycStart

/-! After all multiplier digits, one last sweep adds the saved
carry and compares the result with an all-ones word. -/
namespace BitRace.PowerClass.Shift.Cyclic
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep BitRace.Machines
variable {K N x y t i : ℕ}

def accept (d s : ℕ) := decide (s % (d-1)=0)

theorem agrees {d s t : ℕ} (e : s ≡ t [MOD d-1]) :
    accept d s = accept d t := by
  unfold accept
  rw [show s%(d-1) = t%(d-1) from e]

theorem end_test (e : Cell K ≃ Column (span K)) (x y m : ℕ)
    (c : Digit K) (hk : 0<K) (len : 2≤N) (ts : t < (2^K)^N) (pos : 0<t+c.val)
    (u a b : Bits) :
    Trace (code e) (accept ((2^K)^N) (t+c.val)) (.enter false (finalReg c)) u
      (stack (strip e N x y t m) a) b (1+cost (span K) N) 0 := by
  have large : 2 ≤ 2^K := (show 2^1 ≤ 2^K from Nat.pow_le_pow_right (by decide) hk)
  have grow : 2^K < (2^K)^N := by
    simpa only [pow_one] using (Nat.pow_lt_pow_right large (by omega : 1 < N))
  have d : 2 ≤ (2^K)^N := by omega
  let q := finalReg c
  let r := (walk (gate e) q (strip e N x y t m)).1
  obtain ⟨_,phase,_,_,check⟩ := pass e q N x y t m
  have ready : r.phase=.settle := phase
  have range' : t+c.val < 2*((2^K)^N-1) := by have := c.isLt;omega
  have answer : r.agree=accept ((2^K)^N) (t+c.val) := by
    apply Bool.eq_iff_iff.mpr
    rw [accept,decide_eq_true_eq]
    change r.agree=true ↔ t+c.val ≡ 0 [MOD (2^K)^N-1]
    rw [← close d pos range']
    have eq : total q y t=t+c.val := by simp [q,finalReg,total,add_comm]
    simpa only [eq,show q.agree=true by rfl,true_and] using check
  have stop : code e (.done r) = .stop (accept ((2^K)^N) (t+c.val)) := by
    simp only [code,program,duplex,exit,ready,ite_true,answer]
  have fin := roundtrip (f:=gate e) (exit:=exit) (q:=q) (x:=u) (a:=a) (b:=b)
    (strip e N x y t m) (Trace.stop stop)
  rw [length_strip] at fin
  exact fin

theorem advance_value (B d x y t c i : ℕ) (dpos : 0<d)
    {v : ℕ} (turnY : v ≡ B*y [MOD d-1]) :
    let T := c+t+(x/B^i%B)*y
    T%d+T/d+x/B^(i+1)*v ≡ t+c+x/B^i*y [MOD d-1] := by
  dsimp only
  refine ((turn dpos _).add (turnY.mul_left (x/B^(i+1)))).trans ?_
  rw [pow_succ,← Nat.div_div_eq_div_mul]
  have e := Nat.mod_add_div (x/B^i) B
  unfold Nat.ModEq
  congr 1
  linarith only [congrArg (· * y) e]

end BitRace.PowerClass.Shift.Cyclic


/-! Exact clock for the main multiplication loop. -/
namespace BitRace.PowerClass.Shift.Cyclic
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep BitRace.Machines
variable {K N x y t i : ℕ}

theorem drive (e : Cell K ≃ Column (span K)) (hk : 0<K) (len : 2≤N)
    (xs : x < (2^K)^N) (ys : y < (2^K)^N) (ts : t < (2^K)^N)
    (lo : i<N) (c : Digit K) (pos : 0<t+c.val) (u a b : Bits) :
    Trace (code e) (accept ((2^K)^N) (t+c.val+x/(2^K)^i*y))
      (.enter false (work K N i x y c)) u
      (stack (strip e N x y t (2^(i+1))) a) b
      ((N-i+1)*cost (span K) N+1) 0 := by
  induction h : N-i using Nat.strong_induction_on generalizing i y t c with
  | ind k ih =>
    let q := work K N i x y c
    let B := 2^K
    let D := B^N
    let T := total q y t
    let Y := emit q y%D
    let cols := strip e N x y t (2^(i+1))
    let r := (walk (gate e) q cols).1
    have good : 0<B := by unfold B;positivity
    have dp : 0<D := pow_pos good _
    have active' : q.phase ≠ .settle ∧ q.phase ≠ .prepare := by
      simp only [q,work,active];split <;> simp
    have rot : Y ≡ B*y [MOD D-1] := by
      unfold Y emit
      rw [ite_eq_right active'.2]
      exact roll good (by omega) ys
    have resume : q.mark=false := rfl
    obtain ⟨written,mode,_,saved⟩ := bounded e q x (2^(i+1)) ys ts resume
    have out : r.carry.val=T/D := saved
    have Ylo : Y<D := Nat.mod_lt _ dp
    have Tlo : T%D<D := Nat.mod_lt _ dp
    have live : 0<T%D+r.carry.val := by
      rw [out]
      exact positive _ _ (show 0<c.val+t+(x/B^i%B)*y by omega)
    have eq : accept D (T%D+r.carry.val+x/B^(i+1)*Y) =
        accept D (t+c.val+x/B^i*y) := by
      rw [out]
      exact agrees (advance_value B D x y t c.val i dp rot)
    have sorted : (walk (gate e) q cols).2 = strip e N x Y (T%D) (2^(i+1+1)) := by
      rw [show 2^(i+1+1)=2*2^(i+1) from pow_succ' _ _]
      exact written
    have go : Trace (code e) (accept D (t+c.val+x/B^i*y)) (.done r) u
        (stack (strip e N x Y (T%D) (2^(i+1+1))) a) b
        ((N-(i+1)+1)*cost (span K) N+1) 0 := by
      apply proceed e r (fun z => active'.1 (mode.symm.trans z))
      rw [← eq]
      rcases (show i+1≤N from lo).eq_or_lt with end'|more
      · have phase : r.phase=.last := by
          rw [show r.phase=q.phase from mode]
          simp [q,work,active,end']
        rw [next,ite_eq_left phase,end',Nat.div_eq_of_lt xs,zero_mul,add_zero,
          Nat.sub_self,zero_add,one_mul,add_comm (cost (span K) N) 1]
        exact end_test e x Y _ r.carry hk len Tlo live u a b
      · have phase : q.phase ≠ .last := by simp [q,work,active,more.ne]
        have follow : next r=work K N (i+1) x Y r.carry :=
          following e q x y t more phase resume
        rw [follow]
        exact ih _ (by omega) Ylo Tlo more r.carry live rfl
    rw [← sorted] at go
    have path := roundtrip (f:=gate e) (exit:=exit) (q:=q) cols go
    rw [show cols.length=N from length_strip _ _ _ _ _ _,
      show (N-(i+1)+1)*cost (span K) N+1+cost (span K) N =
        (k+1)*cost (span K) N+1 by
        rw [show N-(i+1)+1=k by omega,add_mul,one_mul];omega] at path
    exact path

end BitRace.PowerClass.Shift.Cyclic


/-! Full wrapped equality check, starting on a complement
track and using no high product track. -/
namespace BitRace.PowerClass.Shift.Cyclic
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep BitRace.Machines
variable {K N x y z : ℕ}

theorem complement {D : ℕ} (small : z < D-1) (x y : ℕ) :
    accept D (D-1-z+x*y) = decide (x*y%(D-1)=z) := by
  let m := D-1
  have zero (v : ℕ) : v%m=0 ↔ v ≡ 0 [MOD m] := by simp [Nat.ModEq]
  apply Bool.eq_iff_iff.mpr
  rw [accept,decide_eq_true_eq,decide_eq_true_eq,zero]
  have a : x*y%m=z ↔ x*y ≡ z [MOD m] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (show z < m from small)]
  change m-z+x*y ≡ 0 [MOD m] ↔ x*y%m=z
  rw [a]
  constructor
  · intro ok
    have r := ok.add_right z
    rw [add_right_comm,Nat.sub_add_cancel small.le,zero_add] at r
    exact (show x*y ≡ m+x*y [MOD m] from by simp [Nat.ModEq]).trans r
  · intro ok
    have s := ok.add_left (m-z)
    rw [Nat.sub_add_cancel small.le] at s
    exact s.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))

theorem check (e : Cell K ≃ Column (span K)) (hk : 0<K) (len : 2≤N)
    (xs : x < (2^K)^N) (ys : y < (2^K)^N) (zs : z < (2^K)^N-1)
    (u a b : Bits) :
    let D := (2^K)^N
    Trace (code e) (decide (x*y%(D-1)=z)) (.enter false (boot K)) u
      (stack (strip e N x y (D-1-z) 1) a) b (fee K N) 0 := by
  let D := (2^K)^N
  let t := D-1-z
  let q := boot K
  let cols := strip e N x y t 1
  let r := (walk (gate e) q cols).1
  have ts : t < D := by unfold t D;omega
  have low : 0 < t := Nat.sub_pos_of_lt zs
  have warm : emit q y=y := by simp [q,boot,emit]
  have add : total q y t=t := by simp [q,boot,total]
  obtain ⟨layout,ph,_,carry⟩ := bounded e q x 1 ys ts rfl
  rw [warm,add,Nat.mod_eq_of_lt ys,Nat.mod_eq_of_lt ts] at layout
  have same : r.carry.val=0 := by
    rw [add,Nat.div_eq_of_lt ts] at carry
    exact carry
  have inNext : next r = work K N 0 x y r.carry := by
    have f := following e q x y t (by omega : 0<N) (show q.phase ≠ .last from by simp [q,boot]) rfl
    rw [warm,Nat.mod_eq_of_lt ys] at f
    exact f
  have start := drive e hk len xs ys ts (show 0<N by omega) r.carry (by omega) u a b
  rw [same,add_zero,pow_zero,Nat.div_one,← inNext] at start
  have actual : accept D (t+x*y) = decide (x*y%(D-1)=z) := complement zs x y
  rw [actual] at start
  have go := proceed e r (by rw [show r.phase=q.phase from ph];simp [q,boot]) start
  rw [show strip e N x y t (2^(0+1))=(walk (gate e) q cols).2 from layout.symm] at go
  have trace := roundtrip (f:=gate e) (exit:=exit) (q:=q) cols go
  rw [show cols.length=N from length_strip _ _ _ _ _ _,show
    (N-0+1)*cost (span K) N+1+cost (span K) N=fee K N by
      unfold fee;rw [Nat.sub_zero];ring] at trace
  exact trace

end BitRace.PowerClass.Shift.Cyclic
