import BitRace.Replay.StretchMarkStep

/-! The complete finite marked loop. Each transition is two ordinary
stack sweeps. Neither the number of sweeps nor any changing matrix is
passed to the machine as advice. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend.Crank
open Wheel Replay
variable {K J n p j : ℕ} {S : Type} {a b : Duo} {e : Wire K}
  {P : S → Cmd S} {f : PC K → S} {go : Bool → S} {w x y : Bits} {tree : Tree}

def Post (P : S → Cmd S) (e : Wire K) (go : Bool → S) (J n : ℕ)
    (a : Duo) (w x y : Bits) (tree : Tree) :=
  ∀ c, Chain K a (4*J) c →
    Runs P (go (decide (content a≤1))) w (stack (bed e J c n (2^J)) x) y tree

theorem loop (h : Linked P e f go) (hk : 8≤K) (hj : 0<J)
    (sb : padded (2^K) J b) (hb : odd b)
    (size : height a < (2:ℤ)^(K*J)) (ch : Chain K a j b)
    (out : Post P e go J n a w x y tree)
    (r : ℕ) (steps : j+(r+1)=4*J) :
    Runs P (f (atMix (phase j) (advice K J b))) w
      (stack (bed e J b n (pulse j)) x) y (timed ((r+1)*(2*Mont.cycle K J)) tree) := by
  induction r generalizing j b with
  | zero =>
    rw [Nat.zero_add,one_mul]
    apply turn h (phase j) hk hj sb hb
    let c := jump K J b
    have ext : Chain K a (j+1) c := ch.snoc ⟨_,_,jump_good hk sb hb⟩
    rw [steps] at ext
    have size' := final_value ext size
    have last : (moving j && bit ((2*pulse j)/2^J))=true :=
      (stop_iff (by omega)).mpr steps
    have mark : tag (moving j) (pulse j)=2^J := by
      rw [tag_succ,steps,pulse,Nat.mul_div_cancel_left _ (by decide : 0<4)]
    have res : (decide (height c ≤ 1))=decide (content a ≤ 1) := by
      rw [size']
      simp
    rw [branch,show decide (phase j=3)=moving j from rfl,last,ite_eq_left rfl,mark]
    rw [show decide (height (jump K J b) ≤ 1)=_ from res]
    exact out c ext
  | succ r ih =>
    have high := jump_good hk sb hb
    have fit : padded (2^K) J (jump K J b) := by
      have := high.top
      unfold padded at *
      omega
    have next := ih fit high.pivot (ch.snoc ⟨_,_,high⟩) (by omega)
    have goon := mt (stop_iff (j:=j) (J:=J) (by omega)).mp (by omega)
    rw [Nat.succ_mul (r+1) (2*Mont.cycle K J),add_comm _ (2*Mont.cycle K J),timed_add]
    apply turn h (phase j) hk hj sb hb
    rw [branch,show decide (phase j=3)=moving j from rfl,ite_eq_right goon,tag_succ,phase_succ]
    exact next

theorem run (h : Linked P e f go) (hk : 8≤K) (hj : 0<J)
    (sz : padded (2^K) J a) (ho : odd a)
    (out : Post P e go J n a w x y tree) :
    Runs P (f (start K false 0)) w (stack (bed e J a n 1) x) y
      (timed ((8*J+1)*Mont.cycle K J) tree) := by
  have size : height a<(2:ℤ)^(K*J) := by
    rw [pow_mul]
    have u : 1≤((2:ℤ)^K)^J := one_le_pow₀ (one_le_pow₀ (by decide))
    unfold padded at sz
    omega
  have i := loop h hk hj sz ho size .nil out (4*J-1) (by omega)
  rw [show (8*J+1)*Mont.cycle K J =
    Mont.cycle K J + (4*J-1+1)*(2*Mont.cycle K J) by
      rw [Nat.sub_add_cancel (by omega : 1≤4*J)];ring,timed_add]
  apply rotate h false 0 hk hj sz
  exact i

end BitRace.PowerClass.Stretch.Sparse.Descend.Crank
