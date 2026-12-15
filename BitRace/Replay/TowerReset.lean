import BitRace.Replay.TowerPass

/-! 末轮后的往返同时构造下一个乘数对、保留目标、清空部分积并比较大小。 -/

namespace BitRace.Tower
open EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Frame.Factor.Half

variable {K N x y z t i m c s L : ℕ} {e : Lane K ≃ Column (width K)}

abbrev Reset (K : ℕ) := Digit K × Bool × Bool × Bool

def rebuild (e : Lane K ≃ Column (width K)) : Rule (Reset K) (width K) :=
  fun q col =>
    let (_,_,z,t,_) := e.symm col
    let v := q.1.val + t.val
    ((digit K (v/2^K),false,lt t.val z.val q.2.2.1,lt z.val t.val q.2.2.2),
     e (t,digit K v,z,0,q.2.1))

def seed (K c : ℕ) : Reset K := (digit K c,true,false,false)

theorem moved (e : Lane K ≃ Column (width K)) (x y m : ℕ)
    (carry : Digit K) (mark l r : Bool) (ht : t < (2^K)^N) (hz : z < (2^K)^N) :
    let w := walk (rebuild e) (carry,mark,l,r) (rows e N x y z t m)
    w.2=rows e N t (carry.val+t) z 0 mark.toNat ∧ w.1.2.2=(lt t z l,lt z t r) := by
  induction N generalizing x y m t z carry mark l r with
  | zero =>
    rw [pow_zero] at ht hz
    simp [rows,walk,lt,show t=0 by omega,show z=0 by omega]
  | succ N ih =>
    have cut (a : ℕ) (h : a < (2^K)^(N+1)) : a/2^K < (2^K)^N := by
      rwa [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ]
    let d := digit K ((carry.val+t%2^K)/2^K)
    have hi : (carry.val+t%2^K)/2^K < 2^K := by
      have := Nat.mod_lt t (by positivity : 0<2^K)
      have h := carry.isLt
      by_cases k : K=0
      · subst K;norm_num at *;omega
      have hp : 2 ≤ 2^K := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤K)
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      nlinarith
    have add : d.val+t/2^K=(carry.val+t)/2^K := by
      have val : d.val=(carry.val+t%2^K)/2^K := Nat.mod_eq_of_lt hi
      rw [val]
      conv => rhs; arg 1; arg 2; rw [← Nat.mod_add_div t (2^K)]
      rw [← add_assoc,Nat.add_mul_div_left _ _ (by positivity)]
    have digs : digit K (carry.val+t%2^K)=digit K (carry.val+t) := by
      exact Fin.ext (Nat.add_mod_mod _ _ _)
    have cl : lt (t/2^K) (z/2^K) (lt (digit K t).val (digit K z).val l) = lt t z l :=
      lt_digit t z l (by positivity)
    have cr : lt (z/2^K) (t/2^K) (lt (digit K z).val (digit K t).val r) = lt z t r :=
      lt_digit z t r (by positivity)
    have mm : mark.toNat/2=0 := Nat.div_eq_of_lt (Bool.toNat_lt _)
    have mz : decide (mark.toNat%2=1)=mark := by cases mark <;> rfl
    have dz : digit K 0=0 := Fin.ext (Nat.zero_mod _)
    obtain ⟨one,two⟩ := ih (x/2^K) (y/2^K) (m/2) d false
      (lt (digit K t).val (digit K z).val l) (lt (digit K z).val (digit K t).val r)
      (cut t ht) (cut z hz)
    rw [add,Bool.toNat_false] at one
    rw [cl,cr] at two
    simp only [rows,walk,rebuild,Equiv.symm_apply_apply,lane,mm,mz,Nat.zero_div,dz]
    refine ⟨congrArg₂ List.cons ?_ one,two⟩
    exact congrArg (fun a => e (digit K t,a,digit K z,0,mark)) digs

theorem reset (e : Lane K ≃ Column (width K)) (x y m : ℕ)
    (hc : c < 2^K) (ht : t < (2^K)^N) (hz : z < (2^K)^N) :
    let w := both (act (rebuild e)) (seed K c) (rows e N x y z t m)
    w.2 = frame e N t (t+c) z 0 ∧
      w.1.2.2 = (decide (t<z),decide (z<t)) := by
  obtain ⟨a,b⟩ := moved e x y m (digit K c) true false false ht hz
  rw [show (digit K c).val=c from Nat.mod_eq_of_lt hc,add_comm] at a
  simp only [both,seed,walk_back,EF.Criterion.Sweep.flip_flip,
    show act (rebuild e) false = rebuild e from rfl]
  refine ⟨?_,?_⟩
  · simpa only [frame,pow_zero,one_mul,Nat.mod_one,zero_mul,Bool.toNat_true] using a
  · simpa only [lt,Bool.false_eq_true,and_false,or_false] using b

end BitRace.Tower
