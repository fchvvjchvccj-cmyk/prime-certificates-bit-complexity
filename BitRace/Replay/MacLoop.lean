import BitRace.Replay.MacWire

/-! A non-halting multiplication loop. It returns both original
operands, along with an exact end-around sum and the carry
needed for normalization. -/
namespace BitRace.PowerClass.Shift.Cyclic.Output
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep Replay
variable {K N t x y v i : ℕ} {S : Type} {u a b : Bits} {tree : Tree}

theorem loop (e : Cell K ≃ Column (span K)) (go : Digit K → S) {L : S → Cmd S}
    (len : 2 ≤ N) (xs : x < (2^K)^N)
    (start : v < (2^K)^N-1) (ys : y < (2^K)^N-1) (ts : t < (2^K)^N)
    (where' : y ≡ (2^K)^i*v [MOD (2^K)^N-1]) (lo : i<N) (c : Digit K)
    (done : ∀ (t' : ℕ) (c' : Digit K), t' < (2^K)^N →
      t'+c'.val ≡ t+c.val+x/(2^K)^i*y [MOD (2^K)^N-1] →
      Runs L (go c') u (stack (strip e N x v t' 0) a) b tree) :
    Runs (script e go L) (.inl (.enter false (work K N i x y c)))
      u (stack (strip e N x y t (2^(i+1))) a) b
      (timed ((N-i)*cost (span K) N) tree) := by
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
    have init : q.phase≠.prepare := by simp only [q,work,active];split <;> simp
    have rot : Y ≡ B*y [MOD D-1] := by
      unfold Y emit
      rw [ite_eq_right init]
      exact roll good (by omega) (ys.trans_le (Nat.sub_le _ _))
    have low : Y < D-1 := by
      unfold Y emit
      rw [ite_eq_right init]
      exact rotated good (by omega) ys
    have prev : Y ≡ B^(i+1)*v [MOD D-1] := by
      rw [pow_succ',mul_assoc]
      exact rot.trans (where'.mul_left B)
    have mark : q.mark=false := rfl
    obtain ⟨written,mode,_,saved⟩ :=
      bounded e q x (2^(i+1)) (ys.trans_le (Nat.sub_le _ _)) ts mark
    have out : r.carry.val=T/D := saved
    have Tlo : T%D<D := Nat.mod_lt _ dp
    have state : T%D+r.carry.val+x/B^(i+1)*Y ≡ t+c.val+x/B^i*y [MOD D-1] := by
      rw [out]
      exact advance_value B D x y t c.val i dp rot
    have sorted : (walk (gate e) q cols).2 = strip e N x Y (T%D) (2^(i+1+1)) := by
      rw [show 2^(i+1+1)=2*2^(i+1) from pow_succ' _ _]
      exact written
    have later : Runs (script e go L) (addr go (.done r)) u
        (stack (strip e N x Y (T%D) (2^(i+1+1))) a) b
        (timed ((N-(i+1))*cost (span K) N) tree) := by
      rcases (show i+1≤N from lo).eq_or_lt with end'|more
      · have phase : r.phase=.last := by
          rw [show r.phase=q.phase from mode]
          simp [q,work,active,end']
        have restored : Y=v := by
          rw [end'] at prev
          have back := prev.trans ((high good (by omega : 0<N)).mul_right v)
          rw [one_mul] at back
          exact back.eq_of_lt_of_lt low start
        rw [end',Nat.div_eq_of_lt xs,zero_mul,add_zero] at state
        rw [addr,ite_eq_left phase,end',zero_mark,restored,Nat.sub_self,zero_mul]
        exact resume e go (done _ _ Tlo state)
      · have phase : q.phase≠.last := by simp [q,work,active,more.ne]
        have follow : next r = work K N (i+1) x Y r.carry :=
          following e q x y t more phase mark
        rw [addr,ite_eq_right (fun z => phase (mode.symm.trans z)),follow]
        exact ih _ (by omega) low Tlo prev more r.carry
          (fun t' c' s rel => done t' c' s (rel.trans state)) rfl
    rw [← sorted] at later
    have run := sweep e go q cols later
    rw [show cols.length=N from length_strip _ _ _ _ _ _,← timed_add,
      show cost (span K) N+(N-(i+1))*cost (span K) N=k*cost (span K) N by
        rw [show k=1+(N-(i+1)) by omega,add_mul,one_mul]] at run
    exact run

end BitRace.PowerClass.Shift.Cyclic.Output
