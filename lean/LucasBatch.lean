import LucasTemplate
import BitRace.BatchRace

/-! 接入协作版 Parallel.run。固定配置使用有限表选两组系数，模数来自实际五轨帧。 -/
namespace BitRace.EF.Criterion.LucasBatch

open BitRace.Replay Sweep MulDigit
open BitRace.PowerClass
open Shift.Cyclic Shift.Packed
open LucasTemplate (Binary key)
open LucasSweep (Full)

variable {K h D H n x : ℕ} {Q S : Type} {u a b : Bits} {tree : Tree}

def shiftBy (K i : ℕ) (v : Parallel.Vector h) : Parallel.Vector h :=
  fun j => v j / (2^K)^i

def block (e : Parallel.Code h K) (f g : Parallel.Vector h) (r t i : ℕ) (z : Digit K) :=
  e (Parallel.cell K (shiftBy K i f) (shiftBy K i g) (fun _ => 0)
    z.val (r/2^i) (t/2^i))

private theorem next (v : Parallel.Vector h) (i : ℕ) :
    shiftBy K (i+1) v = shiftBy K i (Parallel.divide K v) := by
  funext j
  simp only [shiftBy,Parallel.divide,pow_succ' (2^K),Nat.div_div_eq_div_mul]

/-- 两个全局标志按二进制右移，系数及模数按 K 位右移。 -/
theorem rendered (e : Parallel.Code h K) (f g : Parallel.Vector h) (N n r t : ℕ) :
    LucasTemplate.render (block e f g r t) N n =
      Parallel.rows e N f g (fun _ => 0) n r t := by
  induction N generalizing f g n r t with
  | zero => rfl
  | succ N ih =>
    have ht : (fun i => block e f g r t (i+1)) =
        block e (Parallel.divide K f) (Parallel.divide K g) (r/2) (t/2) := by
      funext i z
      simp only [block,next,pow_succ' 2,Nat.div_div_eq_div_mul]
    have hz : Parallel.divide K (fun _ : ZMod h => 0) = fun _ => 0 := by
      funext j
      simp [Parallel.divide]
    rw [LucasTemplate.render,ht,ih,Parallel.rows,hz]
    simp [block,shiftBy,Parallel.cell,digit]

structure Recipe (Q : Type) (h K : ℕ) where
  seed : Q
  observe : Q → Column (Mont.wide K) → Q
  admit : Q → Bool
  left : Q → Parallel.Vector h
  right : Q → Parallel.Vector h
  rounds : Q → ℕ

variable (d : Full K) (w : Mont.Ext K) (c : Binary K) (e : Parallel.Code h K)
  (s : Cell K ≃ Column (span K)) (F : Recipe Q h K)

def table (N : ℕ) : LucasTemplate.Table Q (Mont.wide K) K (Parallel.width h K) where
  sample := F.seed
  step := F.observe
  valid q := F.admit q && decide (0 < F.rounds q ∧ F.rounds q < N)
  lane q := block e (F.left q) (F.right q) 1 (2^(N-F.rounds q))

def spec (D H : ℕ) := LucasTemplate.spec d w c (table e F (D+H)) D H

def select (D n x : ℕ) := (BitRace.Frame.ready d w D n x).foldl F.observe F.seed

theorem prepared (H : ℕ) (hn : n < (2^K)^D) :
    let q := select d w F D n x
    LucasLoad.output (spec d w c e F D H) (BitRace.Frame.ready d w D n x) =
      Parallel.rows e (D+H) (F.left q) (F.right q) (fun _ => 0) n 1 (2^(D+H-F.rounds q)) := by
  dsimp only [spec]
  rw [LucasTemplate.framed _ _ _ _ _ _ _ hn]
  exact rendered _ _ _ _ _ _ _

abbrev Place (Q S : Type) (h K D H : ℕ) :=
  LucasLoad.Addr Q (Parallel.State h K S) (Mont.wide K) K (Parallel.width h K) D H

variable [NeZero h] (j : ZMod h) (go : Bool → S) (P : S → Cmd S)

noncomputable def launch (_ : Q) : Parallel.State h K S := .inl (.enter false (Parallel.init h K))

noncomputable def program (D H : ℕ) : Place Q S h K D H → Cmd (Place Q S h K D H) :=
  LucasLoad.program (spec d w c e F D H) launch (Parallel.machine e s d j go P)

def boot (S : Type) (D H : ℕ) : Place Q S h K D H :=
  LucasLoad.entry (spec d w c e F D H) (Parallel.State h K S)

def price (h K D H : ℕ) :=
  LucasTemplate.fee K (Parallel.width h K) D H + Parallel.price h K (D+H) (D+H+2)

def allowed (D H n x : ℕ) :=
  (table e F (D+H)).valid (select d w F D n x)

theorem frameSize (N n x : ℕ) : (BitRace.Frame.ready d w N n x).length = N :=
  Mont.sheet_length _ _ _ _ _ _ _ _ _

theorem stopped {M : ℕ} (bad : M ≠ D ∨ allowed d w e F M H n x = false) :
    Runs (program d w c e s F j go P D H) (boot d w c e F S D H) u
      (stack (BitRace.Frame.ready d w M n x) a) b
      (timed (LucasMove.price (Mont.wide K) K M) (.halt false)) := by
  have hbad : M ≠ D ∨ allowed d w e F D H n x = false := by
    by_cases h : M = D
    · subst M; exact bad
    exact .inl h
  have r := LucasLoad.stopped (u := u) (a := a) (b := b) (spec d w c e F D H) launch
    (Parallel.machine e s d j go P) (BitRace.Frame.ready d w M n x)
  rw [frameSize] at r
  apply r
  rcases hbad with h | h
  · exact .inl h
  · by_cases hm : M = D
    · subst M; exact .inr h
    exact .inl hm

/-- 此处所有界均约束观察器实际选出的系数，不能由外部声称判断已通过。 -/
structure Safe (F : Recipe Q h K) (N n : ℕ) (q : Q) (j : ZMod h) : Prop where
  fits : ∀ i, F.left q i < (2^K)^(F.rounds q)
  xs : ∀ i, cyc (F.left q) (F.right q) i < (2^K)^N
  space : cyc (F.left q) (F.right q) j+n ≤ (2^K)^N
  near : ∀ i, cyc (F.left q) (F.right q) i <
    cyc (F.left q) (F.right q) j+(2^K)^(N-F.rounds q)*n
  back : ∀ i, cyc (F.left q) (F.right q) j <
    cyc (F.left q) (F.right q) i+(2^K)^(N-F.rounds q)*n

theorem run (hk : 0 < K) (odd : Odd n) (hn : n < (2^K)^D)
    (allow : allowed d w e F D H n x = true)
    (safe : Safe F (D+H) n (select d w F D n x) j)
    (r : let q := select d w F D n x
         let v := cyc (F.left q) (F.right q)
         ∀ out, Parallel.View e s out (D+H)
           (Parallel.rest K n (v j) (D+H-F.rounds q) v) (v j) n 0 →
           Runs P (go (Parallel.agree n v (v j))) u (stack out a) b tree) :
    Runs (program d w c e s F j go P D H) (boot d w c e F S D H) u
      (stack (BitRace.Frame.ready d w D n x) a) b (timed (price h K D H) tree) := by
  let q := select d w F D n x
  have lim : 0 < F.rounds q ∧ F.rounds q < D+H :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp allow).2
  have ns := hn.trans_le (Nat.pow_le_pow_right (by positivity : 0 < 2^K) (Nat.le_add_right D H))
  rw [price,timed_add]
  apply LucasTemplate.load d w c (table e F (D+H)) launch (Parallel.machine e s d j go P) hn allow
  dsimp only
  change Runs _ _ _ (stack (LucasTemplate.render (block e (F.left q) (F.right q) 1
    (2^(D+H-F.rounds q))) (D+H) n) a) _ _
  rw [rendered]
  exact Parallel.run e s d go hk (F.left q) (F.right q) j odd lim.1 lim.2
    safe.fits safe.xs safe.space ns safe.near safe.back r

theorem prices :
    LucasMove.price (Mont.wide 16384) 16384 9 = 884765 ∧
    LucasTemplate.fee 16384 (Parallel.width 19 16384) 9 3 = 12435760 ∧
    price 13 16384 9 3 = 449309472 ∧ price 17 16384 9 3 = 583792080 ∧
    price 19 16384 9 3 = 651033384 := by decide +kernel

end BitRace.EF.Criterion.LucasBatch
