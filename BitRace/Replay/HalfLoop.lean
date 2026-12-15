import BitRace.Replay.FactorHalf

/-! 末余数与固定幂块的最大公因数决定最后需要再除哪一个平方。
    每个被提取的完整平方块只用一次往返。 -/

namespace BitRace.Frame.Factor.Half
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K N x n t X q j k v i z : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
  {d : Mont.Ext K} {S : Type} {D A : Digit K}

variable (exit : S) (L : S → Cmd S) {u a b : Bits} {tree : Tree} {m : Digit K}
  {st : Task K}

theorem move (first : st.mode ≠ .last) (dv : D.val ∣ x) :
    wire q D A exit (.done (st,digit K (x%D.val))) =
      wire q D A exit (.enter false (pairAt D A)) := by
  have eq : digit K (x%D.val) = 0 := by
    rw [Nat.mod_eq_zero_of_dvd dv]
    exact Fin.ext (Nat.zero_mod _)
  simp [wire,first,nextReg,eq]

theorem halt (first : st.mode ≠ .last) (hD : 0 < D.val) (rem : ¬ D.val ∣ x)
    (m0 : m = digit K (q^(Nat.log q (Nat.gcd D.val x)/2))) :
    wire q D A exit (.done (st,digit K (x%D.val))) =
      wire q D A exit (.enter false (lastAt m)) := by
  have he : (digit K (x%D.val)).val = x%D.val :=
    Nat.mod_eq_of_lt ((Nat.mod_lt _ hD).trans D.isLt)
  have ne : digit K (x%D.val) ≠ 0 := by
    intro z
    exact rem (Nat.dvd_of_mod_eq_zero (by rw [← he,z,Fin.val_zero]))
  simp only [wire,first,↓reduceIte,nextReg,ne,pick_last hD,m0]

theorem run (hD : 0 < D.val) (hA : 0 < A.val) (less : A.val ≤ D.val)
    (last : st.mode ≠ .last) (eq : x = D.val^i*z)
    (hp : 0 < t) (fit : t*x < (2^K)^N) (hz : ¬ D.val ∣ z)
    (low : m = digit K (q^(Nat.log q (Nat.gcd D.val z)/2)))
    (hm : 0 < m.val) (sm : m.val^2 < 2^K) (limit : m.val ≤ z)
    (r : Runs L exit u (stack (sheet e d N z (z/m.val^2) n (m.val*(A.val^i*t)) 0 X) a) b tree) :
    Runs (code e d q D A exit L) (wire q D A exit (.done (st,digit K (x%D.val)))) u
      (stack (candidate e d N n X x t D) a) b
      (timed ((i+1)*Sweep.cost (wide K) N) tree) := by
  have hz' : 0 < z := hm.trans_le limit
  induction i generalizing x t st with
  | zero =>
    rw [pow_zero,one_mul] at eq r
    subst x
    rw [halt exit last hD hz low,zero_add,one_mul]
    have top : z < (2^K)^N := (Nat.le_mul_of_pos_left _ hp).trans_lt fit
    have size : m.val*t < (2^K)^N := by
      rw [mul_comm];exact (Nat.mul_le_mul_left _ limit).trans_lt fit
    exact final_pass exit L hm sm size top r
  | succ i ih =>
    let y := D.val^i*z
    have he : x=D.val*y := by rw [eq,pow_succ',mul_assoc]
    have yx : x/D.val=y := by rw [he,Nat.mul_div_cancel_left _ hD]
    have hy : 0 < y := by unfold y;positivity
    have fy : A.val*t*y < (2^K)^N := by
      refine (Nat.mul_le_mul_right y (Nat.mul_le_mul_right t less)).trans_lt ?_
      rw [mul_comm _ t,mul_assoc,← he]
      exact fit
    have dy : A.val*t < (2^K)^N := (Nat.le_mul_of_pos_right _ hy).trans_lt fy
    have top : x/D.val < (2^K)^N := by
      rw [yx]
      exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos hA hp)).trans_lt fy
    rw [pow_succ A.val i,mul_assoc (A.val^i) A.val t] at r
    have next := ih (st := ⟨.next,D,A⟩) (by simp) (x := y) rfl (Nat.mul_pos hA hp) fy r
    rw [move exit last (show D.val ∣ x from ⟨y,he⟩),Nat.succ_mul,add_comm,timed_add]
    have step := pair_cycle e d hD dy top n X
    rw [yx] at step
    exact cycle exit L (sheet_length ..) step next

theorem execute (hD : 0 < D.val) (hA : 0 < A.val) (less : A.val ≤ D.val)
    (ho : Odd n) (hn : 1 < n) (fit : n < (2^K)^N)
    (eq : n-1=D.val^i*z) (hz : ¬ D.val ∣ z)
    (low : m = digit K (q^(Nat.log q (Nat.gcd D.val z)/2)))
    (hm : 0 < m.val) (sm : m.val^2 < 2^K) (limit : m.val ≤ z)
    (r : Runs L exit u (stack (sheet e d N z (z/m.val^2) n (m.val*A.val^i) 0 X) a) b tree) :
    Runs (code e d q D A exit L) (wire q D A exit (.enter false (start D))) u
      (stack (Frame.ready e d N n X) a) b (timed (bill K N i) tree) := by
  have next := run exit L (st := ⟨.first,D,D⟩) hD hA less (by simp) eq
    (show 0 < 1 by decide) (by rw [one_mul];omega : 1*(n-1)<(2^K)^N)
    hz low hm sm limit (by simpa only [mul_one] using r)
  rw [bill,show i+2=(i+1)+1 by omega,Nat.add_mul,one_mul,add_comm,timed_add]
  exact cycle exit L (sheet_length ..) (first_cycle e d hD ho hn fit X) next

end BitRace.Frame.Factor.Half
