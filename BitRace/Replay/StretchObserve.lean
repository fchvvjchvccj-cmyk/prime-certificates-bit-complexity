import BitRace.Replay.StretchGlance

/-! Charge a normal scan both to recover the next matrix and to
step a movable one-hot counter. The final bit signals exhaustion. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend
open Wheel Slide

variable {K J : ℕ} {a : Duo}

def shifted (spin : Bool) (x : Bool) (p : ℕ) :=
  if spin then x.toNat+2*p else p

def observe (e : Wire K) (spin : Bool) : Rule (Glance K) (5*K+1) where
  step q b :=
    let d := e.symm b
    let h := readHead d
    let z := extract d
    (scanDigit q z h.2,some (e (label K z (h.1,if spin then q.2.2.2 else h.2))))
  final _ := none

theorem on_bed (e : Wire K) (spin : Bool) (q : Glance K) (n p : ℕ) (a : Duo) (J : ℕ) :
    (flow (observe e spin) q (bed e J a n p)).2 =
    bed e J a n (shifted spin q.2.2.2 p) := by
  induction J generalizing n p a q with
  | zero => rfl
  | succ j ih =>
    let d := lowPair ((2:ℤ)^K) a
    let v := scanDigit q d (bit p)
    have x : bit (shifted spin q.2.2.2 p) = (if spin then q.2.2.2 else bit p) ∧
        shifted spin q.2.2.2 p/2 = shifted spin v.2.2.2 (p/2) := by
      cases spin
      · exact ⟨rfl,rfl⟩
      · exact ⟨(bit_inc _ _).1,(bit_inc _ _).2.trans (bit_lift p).symm⟩
    have tick : (observe e spin).step q (e (label K d (stamp K n p))) =
        (v,some (e (label K d (stamp K n (shifted spin q.2.2.2 p))))) := by
      simp only [observe,Equiv.symm_apply_apply,d,v,read_label]
      simp only [readHead,label,stamp,x.1]
    change (flow (observe e spin) q
      (e (label K d (stamp K n p)) :: bed e j (highPair (2^K) a) (n/2^K) (p/2))).2 =
        _ :: bed e j (highPair (2^K) a) (n/2^K) (shifted spin q.2.2.2 p / 2)
    rw [flow,tick,x.2]
    exact congrArg (List.cons _) (ih v (n/2^K) (p/2) (highPair (2^K) a))

def viewed (e : Wire K) (spin : Bool) (q : Glance K)
    (J : ℕ) (a : Duo) (n p : ℕ) :=
  (flow (observe e spin) q (bed e J a n p)).1

theorem head_step (e : Wire K) (spin : Bool) (q : Glance K) (n p : ℕ) (a : Duo) (J : ℕ) :
    viewed e spin q (J+1) a n p =
    viewed e spin (scanDigit q (lowPair (2^K) a) (bit p)) J (highPair (2^K) a) (n/2^K) (p/2) := by
  unfold viewed
  rw [bed,bed,digits,deck,flow]
  simp only [observe,Equiv.symm_apply_apply,read_label]
  rfl

end BitRace.PowerClass.Stretch.Sparse.Descend
