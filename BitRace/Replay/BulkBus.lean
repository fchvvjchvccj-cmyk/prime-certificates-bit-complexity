import BitRace.Replay.BulkPass

/-! One sweep per digit of the first vector. The leading
direction takes the multiplier along the Y track. -/
namespace BitRace.PowerClass.Parallel
open EF.Criterion EF.Criterion.Sweep Shift.Packed
variable {h K N i R : ℕ} [NeZero h]
  (e : Code h K) (x y : Vector h) (n : ℕ)

def shift (K i : ℕ) (y : Vector h) : Vector h := fun j => (2^K)^i * y j
def left (K i : ℕ) (x : Vector h) : Vector h := fun j => x j%(2^K)^i
def block (K i : ℕ) (x : Vector h) : Vector h := fun j => x j/(2^K)^i%2^K

def initialRows (N R i : ℕ) := rows e N x (shift K i y) (cyc (left K i x) y)
  n (2^i) (2^(N-R+i))

theorem update (K i : ℕ) :
    sumAt (init h K) (block K i x) (shift K i y) (cyc (left K i x) y) =
      cyc (left K (i+1) x) y := by
  funext j
  change 0+cyc (left K i x) y j+cyc (block K i x) (shift K i y) j = _
  rw [zero_add,cyc,cyc,cyc,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  unfold left block shift
  rw [Nat.mod_pow_succ]
  ring

theorem unit_step (limit : R ≤ N) (lt : i < R) :
    let v := both (act (Parallel.rule e)) (init h K) (initialRows e x y n N R i)
    v.2 = initialRows e x y n N R (i+1) ∧ (v.1.2.2.2.2=true ↔ i+1=R) := by
  have ready : held (init h K) x (shift K i y) (2^i) (block K i x) := by
    exact fun j k => Or.inr ⟨i,rfl,dvd_mul_right _ _,rfl⟩
  have rise : moved (init h K) (shift K i y) = shift K (i+1) y := by
    funext j
    change 0+2^K*((2^K)^i*y j)=(2^K)^(i+1)*y j
    rw [pow_succ',mul_assoc,zero_add]
  obtain ⟨out,last⟩ := pass e N ready (cyc (left K i x) y) n (2^(N-R+i))
  have off : (init h K).2.2.2.1=false := rfl
  have off' : (init h K).2.2.2.2=false := rfl
  rw [rise,update,off,off',Bool.toNat_false,zero_add,zero_add,← pow_succ',← pow_succ'] at out
  rw [off',Bool.toNat_false,zero_add,Shift.Cyclic.after_mark (by omega : N-R+i < N)] at last
  simp only [both,walk_back,Sweep.flip_flip,initialRows]
  rw [← Nat.add_assoc (N-R) i 1]
  exact ⟨out,last.trans (by omega)⟩

theorem result (N R : ℕ) (le : R ≤ N) (fits : ∀ j, x j < (2^K)^R) :
    initialRows e x y n N R R =
      rows e N x (shift K R y) (cyc x y) n (2^R) (2^N) := by
  have eq : left K R x = x := funext fun i => Nat.mod_eq_of_lt (fits i)
  rw [initialRows,Nat.sub_add_cancel le,eq]

theorem begin_rows (N R : ℕ) :
    initialRows e x y n N R 0 =
      rows e N x y (fun _ => 0) n 1 (2^(N-R)) := by
  have eq : cyc (left K 0 x) y = fun _ => 0 := by funext j;simp [cyc,left,Nat.mod_one]
  have a : shift K 0 y=y := by funext j;simp [shift]
  rw [initialRows,eq,a,pow_zero,Nat.add_zero]

end BitRace.PowerClass.Parallel


/-! Physical multiplication time and the unmodified input-modulus
rail. Subsequent computation starts without a synthetic jump. -/
namespace BitRace.PowerClass.Parallel
open EF.Criterion EF.Criterion.Sweep Shift.Packed Replay
variable {h K N R : ℕ} [NeZero h] {S : Type} {a b u : Bits} {tree : Tree}

abbrev Place (h K : ℕ) := PC (Control h K) (width h K)

noncomputable def atEnd (q : S) : Place h K → Place h K ⊕ S
  | .done p => if p.2.2.2.2 then .inr q else .inl (.enter false (init h K))
  | r => .inl r

noncomputable def program (e : Code h K) (q : S) (L : S → Cmd S) :
    Place h K ⊕ S → Cmd (Place h K ⊕ S)
  | .inl r => command (act (Parallel.rule e)) (atEnd q) r
  | .inr p => Frame.Watch.lift (L p)

theorem finite (K h : ℕ) [NeZero h] [Fintype S] : Nonempty (Fintype (Place h K ⊕ S)) :=
  ⟨inferInstance⟩

theorem links (e : Code h K) (q : S) (L : S → Cmd S) :
    Connected (Parallel.program e q L) (act (Parallel.rule e)) (atEnd q) := by
  intro r live
  cases r with
  | done p => exact (live p rfl).elim
  | _ => rfl

theorem tail (e : Code h K) (q : S) {L : S → Cmd S} {p : S} (r : Runs L p u a b tree) :
    Runs (Parallel.program e q L) (.inr p) u a b tree := by
  induction r with
  | halt h => exact .halt (by rw [Parallel.program,h];rfl)
  | read h _ ih => exact .read (by rw [Parallel.program,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [Parallel.program,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [Parallel.program,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [Parallel.program,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [Parallel.program,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [Parallel.program,h];rfl) ih

def price (h K N R : ℕ) := R*cost (width h K) N

theorem multiply (e : Code h K) (x y : Vector h) (n : ℕ)
    {q : S} {L : S → Cmd S} (pos : 0<R) (le : R ≤ N)
    (fits : ∀ j, x j < (2^K)^R)
    (r : Runs L q u (stack (rows e N x (shift K R y) (cyc x y) n (2^R) (2^N)) a) b tree) :
    Runs (Parallel.program e q L) (.inl (.enter false (init h K))) u
      (stack (rows e N x y (fun _ => 0) n 1 (2^(N-R))) a) b
      (timed (price h K N R) tree) := by
  have call := series (cs:=initialRows e x y n N R) (done:=fun p => p.2.2.2.2)
    (N:=N) (L:=R) (i:=0) (exit:=.inr q) (q:=init h K) (links e q L)
    (fun _ => rfl) (fun _ j => unit_step e x y n le j)
    (fun _ _ => length e _ _ _ _ _ _ _)
    (by rw [result e x y n N R le fits];exact tail e q r) pos
  simpa only [begin_rows,Nat.sub_zero,atEnd,price] using call

end BitRace.PowerClass.Parallel
