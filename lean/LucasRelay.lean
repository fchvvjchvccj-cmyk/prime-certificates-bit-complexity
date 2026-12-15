import LucasNineteen

/-! 从并行比较后的公共模数轨直接装载下一个槽数。模十九命中保证首次比较为真。 -/
namespace BitRace.EF.Criterion.LucasRelay
open BitRace.Replay Sweep MulDigit BitRace.PowerClass Shift.Cyclic Shift.Packed
open LucasSweep (Full)
open LucasTemplate (Binary render)
variable {K h k N n y m : ℕ} {u a b : Bits} {tree : Tree} {S Q : Type}
  [NeZero k] {v : Parallel.Vector h} {out : Parallel.Sheet h K}
  (d : Full K) (c : Binary K) (e : Parallel.Code h K)
  (s : Cell K ≃ Column (Shift.Cyclic.span K)) (f : Parallel.Code k K)

def takeN (z : Column (Parallel.width h K)) : Digit K :=
  (s.symm (Parallel.view e s 0 z)).2.2.1

omit [NeZero k] in
private theorem stripN (N t y n m : ℕ) :
    (strip s N t y n m).map (fun z => c (s.symm z).2.2.1) =
      render (fun _ => c) N n := by
  induction N generalizing t y n m with
  | zero => rfl
  | succ N ih =>
    rw [strip,List.map_cons,render,ih]
    simp [Shift.Cyclic.cell]

omit [NeZero k] in
theorem project (ok : Parallel.View e s out N v y n m) :
    out.map (fun z => c (takeN e s z)) = render (fun _ => c) N n := by
  have eq := stripN c s N (v 0) y n m
  rw [← ok 0,List.map_map] at eq
  exact eq

omit [NeZero k] in
private theorem rewriteRows {W : ℕ} (g : LucasTemplate.LaneAt K W) (N n : ℕ) :
    (render (fun _ => c) N n).mapIdx (fun i z => g i (c.symm z)) = render g N n := by
  induction N generalizing g n with
  | zero => rfl
  | succ N ih =>
    rw [render,render,List.mapIdx_cons,Equiv.symm_apply_apply]
    exact congrArg (List.cons _) (ih (fun i => g (i+1)) _)

variable (F : LucasBatch.Recipe Q k K) (read : Q → Digit K → Q)

def spec (N : ℕ) : LucasLoad.Spec Q (Parallel.width h K) K (Parallel.width k K) N 0 where
  digit z := c (takeN e s z)
  start := F.seed
  step q z := read q (takeN e s z)
  valid := (LucasBatch.table f F N).valid
  low q i z := (LucasBatch.table f F N).lane q i (c.symm z)
  high _ := []
  bound _ := le_rfl

def select (N n : ℕ) := (render (fun _ => c) N n).foldl
  (fun q z => read q (c.symm z)) F.seed

omit [NeZero k] in
theorem selected (ok : Parallel.View e s out N v y n m) :
    LucasLoad.key (spec c e s f F read N) out = select c F read N n := by
  unfold select
  rw [← project c e s ok,List.foldl_map]
  simp [LucasLoad.key,spec]

omit [NeZero k] in
theorem prepared (ok : Parallel.View e s out N v y n m) :
    let q := select c F read N n
    LucasLoad.output (spec c e s f F read N) out =
      Parallel.rows f N (F.left q) (F.right q) (fun _ => 0) n 1 (2^(N-F.rounds q)) := by
  unfold LucasLoad.output
  rw [selected c e s f F read ok]
  simp only [spec,List.append_nil,project c e s ok,rewriteRows,LucasBatch.table,LucasBatch.rendered]

abbrev Addr (Q S : Type) (h k K N : ℕ) :=
  LucasLoad.Addr Q (Parallel.State k K S) (Parallel.width h K) K (Parallel.width k K) N 0

def fee (h k K N : ℕ) := LucasLoad.price (Parallel.width h K) K (Parallel.width k K) N 0
def price (h k K N : ℕ) := fee h k K N + Parallel.price k K N (N+2)

variable (j : ZMod k) (go : Bool → S) (L : S → Cmd S)

noncomputable def program (N : ℕ) : Addr Q S h k K N → Cmd (Addr Q S h k K N) :=
  LucasLoad.program (spec c e s f F read N) LucasBatch.launch (Parallel.machine f s d j go L)

def boot (S : Type) (N : ℕ) := LucasLoad.entry (spec c e s f F read N) (Parallel.State k K S)

theorem run (ok : Parallel.View e s out N v y n m)
    (hk : 0 < K) (odd : Odd n) (hn : n < (2^K)^N)
    (allow : (LucasBatch.table f F N).valid (select c F read N n) = true)
    (safe : LucasBatch.Safe F N n (select c F read N n) j)
    (r : let q := select c F read N n
         let z := cyc (F.left q) (F.right q)
         ∀ cs, Parallel.View f s cs N (Parallel.rest K n (z j) (N-F.rounds q) z) (z j) n 0 →
           Runs L (go (Parallel.agree n z (z j))) u (stack cs a) b tree) :
    Runs (program d c e s f F read j go L N) (boot c e s f F read S N) u
      (stack out a) b (timed (price h k K N) tree) := by
  have len : out.length = N := by simpa [length_strip] using congrArg List.length (ok 0)
  have ht : (LucasLoad.key (spec c e s f F read N) out) = select c F read N n :=
    selected c e s f F read ok
  have guard : (spec c e s f F read N).valid (LucasLoad.key (spec c e s f F read N) out) = true :=
    ht.symm ▸ allow
  let q := select c F read N n
  have hq : 0 < F.rounds q ∧ F.rounds q < N := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp allow).2
  rw [price,timed_add]
  apply LucasLoad.passed (spec c e s f F read N) LucasBatch.launch
    (Parallel.machine f s d j go L) out len guard
  rw [prepared c e s f F read ok]
  exact Parallel.run f s d go hk (F.left q) (F.right q) j odd hq.1 hq.2
    safe.fits safe.xs safe.space hn safe.near safe.back r

theorem refused (ok : Parallel.View e s out N v y n m)
    (bad : (LucasBatch.table f F N).valid (select c F read N n) = false) :
    Runs (program d c e s f F read j go L N) (boot c e s f F read S N) u
      (stack out a) b (timed (LucasMove.price (Parallel.width h K) K N) (.halt false)) := by
  have len : out.length = N := by simpa [length_strip] using congrArg List.length (ok 0)
  have r := LucasLoad.stopped (u := u) (a := a) (b := b) (spec c e s f F read N)
    LucasBatch.launch (Parallel.machine f s d j go L) out
  rw [len] at r
  apply r
  right
  rw [selected c e s f F read ok]
  exact bad

/-- 模十九命中后自动启动第二次真实比较。第二次系数按读出的模数选择。 -/
theorem pair {x : ℕ} (w : Mont.Ext K) (e₁ : Parallel.Code 19 K)
    (hk : 0 < K) (odd : Odd n) (lo : 8*K ≤ n.size) (hi : n.size+12 ≤ 9*K)
    (hn : n < (2^K)^9) (hit : LucasEnds.admit (LucasEnds.memory d w n x) = true)
    (allow : (LucasBatch.table f F 9).valid (select c F read 9 n) = true)
    (safe : LucasBatch.Safe F 9 n (select c F read 9 n) j)
    (r : let q := select c F read 9 n
         let z := cyc (F.left q) (F.right q)
         Restricts n 19 → ∀ cs, Parallel.View f s cs 9
           (Parallel.rest K n (z j) (9-F.rounds q) z) (z j) n 0 →
           Runs L (go (Parallel.agree n z (z j))) u (stack cs a) b tree) :
    let G := LucasNineteen.recipe d w
    let next := program d c e₁ s f F read j go L 9
    let dest := fun _ : Bool => boot c e₁ s f F read S 9
    Runs (LucasBatch.program d w c e₁ s G 0 dest next 9 0)
      (LucasBatch.boot d w c e₁ G (Addr Q S 19 k K 9) 9 0) u
      (stack (BitRace.Frame.ready d w 9 n x) a) b
      (timed (LucasBatch.price 19 K 9 0 + price 19 k K 9) tree) := by
  dsimp only
  rw [timed_add]
  apply LucasNineteen.loaded d w c e₁ s 0 hk odd lo hi hn hit
  intro q z h19 cs view
  exact run d c e₁ s f F read j go L view hk odd hn allow safe (r h19)

theorem costs :
    fee 13 17 16384 12 = 18481612 ∧ fee 17 19 16384 12 = 22020628 ∧
    LucasBatch.price 13 16384 9 3 + price 13 17 16384 12 + price 17 19 16384 12 =
      1700945328 ∧ LucasBatch.price 19 16384 9 0 + price 19 7 16384 9 = 540734460 := by
  decide +kernel

end BitRace.EF.Criterion.LucasRelay
