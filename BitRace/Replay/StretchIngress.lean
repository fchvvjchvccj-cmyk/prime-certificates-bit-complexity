import BitRace.Replay.StretchRebase

namespace BitRace.PowerClass.Stretch.Sparse.Descend
open Wheel Slide

variable {K J n y : ℕ}

abbrev InputFlag := Bool × Bool × Bool
def first : InputFlag := (false,false,true)

def original (q : InputFlag) (y n : ℕ) : Duo :=
  ⟨unsigned y q.1,unsigned n q.2.1⟩

def refresh (q : InputFlag) (d r : Block K) : InputFlag :=
  (carryBit d q.1,carryBit r q.2.1,q.2.2 && decide (d.val=0))

def ingress (e : Wire K) : Rule InputFlag (5*K+1) where
  step q b :=
    let w := e.symm b
    let d := w.2.1
    let r := w.2.2.2.1
    let a := lowPair (2^K) (original q d.val r.val)
    (refresh q d r,some (e (label K a (readHead w))))
  final _ := none

theorem column_step (K y n : ℕ) (q : InputFlag) :
    lowPair (2^K) (original q y n) =
      lowPair (2^K) (original q (low K y).val (low K n).val) ∧
    highPair (2^K) (original q y n) =
      original (refresh q (low K y) (low K n)) (y/2^K) (n/2^K) := by
  obtain ⟨a,b⟩ := stepUnsigned K y q.1
  obtain ⟨c,d⟩ := stepUnsigned K n q.2.1
  simp only [lowPair,original,highPair,a,b,c,d,blockValue,refresh,and_self]

theorem ingress_rows (e : Wire K) (fit : y<(2^K)^J) (u v t p n : ℕ) (q : InputFlag) :
    let r := flow (ingress e) q (rows e J u y v n t p)
    r.2=bed e J (original q y n) n p ∧ r.1.2.2=(q.2.2 && decide (y=0)) := by
  induction J generalizing n y u v t p q with
  | zero =>
    rw [pow_zero] at fit
    simp [bed,digits,deck,rows,flow,ingress,show y=0 by omega]
  | succ J ih =>
    let a := original q y n
    let d := refresh q (low K y) (low K n)
    have z : (ingress e).step q (e (col K u y v n t p)) =
        (d,some (e (label K (lowPair (2^K) a) (stamp K n p)))) := by
      unfold a
      rw [(column_step K y n q).1]
      simp only [ingress,Equiv.symm_apply_apply,col,d,readHead,stamp]
    obtain ⟨tail,ans⟩ := ih (divide_tail (by positivity) fit)
      (u/2^K) (v/2^K) (t/2^K) (p/2) (n/2^K) d
    dsimp only
    rw [rows,flow,z,bed,digits,deck,(column_step K y n q).2]
    refine ⟨congrArg (List.cons _) tail,ans.trans ?_⟩
    have eq : y%2^K=0 ∧ y/2^K=0 ↔ y=0 := by
      constructor
      · rintro ⟨a,b⟩
        simpa [a,b] using (Nat.mod_add_div y (2^K)).symm
      · rintro rfl
        simp
    change ((q.2.2 && decide (y%2^K=0)) && decide (y/2^K=0))=(q.2.2 && decide (y=0))
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc,eq]

end BitRace.PowerClass.Stretch.Sparse.Descend
