import BitRace.Replay.MacLoop

/-! Normalized fused multiply-add. The continuation may be
probabilistic. Neither input operand nor either stack tail is
consumed, and the starting mark is restored. -/
namespace BitRace.PowerClass.Shift.Cyclic.Output
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep Replay
variable {K N x y t : ℕ} {S : Type} {u a b : Bits} {tree : Tree}

abbrev Board (K : ℕ) (S : Type) := State K ⊕ Tail K S

def program (e : Cell K ≃ Column (span K)) (L : S → Cmd S) (s : S) :
    Board K S → Cmd (Board K S) := script e nextClean (clean e L s)

def beginAt (K : ℕ) : Board K S := .inl (.enter false (boot K))

def charge (K N : ℕ) := (N+3)*cost (span K) N

theorem finite (K : ℕ) (S : Type) [Fintype S] : Nonempty (Fintype (Board K S)) :=
  ⟨inferInstance⟩

theorem clock (K N : ℕ) : charge K N = (N+3)*((12*K+8)*N+4) := by
  unfold charge cost span
  ring

theorem add_product (e : Cell K ≃ Column (span K)) {L : S → Cmd S} {s : S}
    (hk : 0<K) (len : 2≤N) (xs : x < (2^K)^N)
    (ys : y < (2^K)^N-1) (ts : t < (2^K)^N)
    (next : Runs L s u (stack (strip e N x y ((t+x*y)%((2^K)^N-1)) 1) a) b tree) :
    Runs (program e L s) (beginAt K) u (stack (strip e N x y t 1) a) b
      (timed (charge K N) tree) := by
  let D := (2^K)^N
  let q := boot K
  let cols := strip e N x y t 1
  let r := (walk (gate e) q cols).1
  let follow := clean e L s
  let after := timed (2*cost (span K) N) tree
  have ylo : y<D := ys.trans_le (Nat.sub_le _ _)
  have warm : emit q y=y := by simp [q,boot,emit]
  have sum : total q y t=t := by simp [q,boot,total]
  obtain ⟨layout,ph,_,carry⟩ := bounded e q x 1 ylo ts rfl
  rw [warm,sum,Nat.mod_eq_of_lt ylo,Nat.mod_eq_of_lt ts] at layout
  have zero : r.carry.val=0 := by
    rw [sum,Nat.div_eq_of_lt ts] at carry
    exact carry
  have inNext : Cyclic.next r = work K N 0 x y r.carry := by
    have f := following e q x y t (by omega : 0<N) (show q.phase≠.last by simp [q,boot]) rfl
    rw [warm,Nat.mod_eq_of_lt ylo] at f
    exact f
  have go : Runs (script e nextClean follow) (addr nextClean (.done r)) u
      (stack (walk (gate e) q cols).2 a) b (timed ((N-0)*cost (span K) N) after) := by
    have running : r.phase ≠ .last := by
      rw [show r.phase=q.phase from ph];simp [q,boot]
    have sorted : (walk (gate e) q cols).2=strip e N x y t (2^(0+1)) := layout
    rw [addr,ite_eq_right running,inNext,sorted]
    apply loop e nextClean len xs ys ys ts (by rw [pow_zero,one_mul]) (by omega) r.carry
    intro t' c' small rel
    apply cleaned e c' hk len ylo small
    rw [zero,add_zero,pow_zero,Nat.div_one] at rel
    rw [show (t'+c'.val)%(D-1)=(t+x*y)%(D-1) from rel]
    exact next
  have run := sweep e nextClean q cols go
  rw [show cols.length=N from length_strip _ _ _ _ _ _] at run
  unfold after at run
  rw [← timed_add,← timed_add,
    show cost (span K) N+(N-0)*cost (span K) N+2*cost (span K) N = charge K N by
      unfold charge;rw [Nat.sub_zero];ring] at run
  exact run

end BitRace.PowerClass.Shift.Cyclic.Output


/-! Return the entire convolution, starting from a zero
accumulator. No target is requested. All subsequent operations
are charged by the continuation's own tree. -/
namespace BitRace.PowerClass.Shift.Cyclic.Output
open EF.Criterion.Sweep Replay Packed
variable {K N h w L : ℕ} [NeZero h] {S : Type} {u a b : Bits} {tree : Tree}

theorem fit (x : ZMod h → ℕ) (sx : ∀ i, x i ≤ L) (big : h*L^2+1<2^w) :
    pack (2^w) x < (2^w)^h-1 := by
  rw [labelled]
  apply strict (NeZero.pos _)
  intro i _
  have := Nat.le_mul_of_pos_left (L^2) (NeZero.pos h)
  have := Nat.le_self_pow (by decide : 2 ≠ 0) L
  have := sx (i:ZMod h)
  omega

theorem convolve (e : Cell K ≃ Column (span K)) {P : S → Cmd S} {s : S}
    (hk : 0<K) (len : 2≤N) (align : w*h=K*N)
    (x y : ZMod h → ℕ) (sx : ∀ i, x i ≤ L) (sy : ∀ i, y i ≤ L)
    (big : h*L^2+1<2^w)
    (next : Runs P s u
      (stack (strip e N (pack (2^w) x) (pack (2^w) y) (pack (2^w) (cyc x y)) 1) a) b tree) :
    Runs (Output.program e P s) (beginAt K) u
      (stack (strip e N (pack (2^w) x) (pack (2^w) y) 0 1) a) b
      (timed (charge K N) tree) := by
  have eq : (2^w)^h = (2^K)^N := by rw [← pow_mul,align,pow_mul]
  have lo := fit x sx big
  have hi := fit y sy big
  have calc' := precise x y sx sy big
  rw [eq] at lo hi calc'
  apply add_product e hk len (lo.trans_le (Nat.sub_le _ _)) hi (by positivity)
  rw [zero_add,calc']
  exact next

theorem prices :
    charge 16384 117 = 2760489120 ∧ charge 16384 207 = 8546898360 ∧
    charge 16384 234 = 10903931076 := by decide +kernel

end BitRace.PowerClass.Shift.Cyclic.Output
