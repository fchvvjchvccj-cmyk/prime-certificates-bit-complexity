import LucasBatch

/-! 固定列数的 Focus 后端。返回值只表示通过一次卷积比较。
    列数不符、未获准或标志位置无效时走短拒绝路径。 -/
namespace BitRace.EF.Criterion.LucasWindow

open BitRace.Replay Sweep BitRace.PowerClass
open Shift.Cyclic Shift.Packed BitRace.Marked.MontGuard
open LucasBatch (Recipe Safe select allowed)
open LucasSweep (Full)
open LucasTemplate (Binary)

variable {K h D H n x M : ℕ} {Q : Type} [NeZero h]

/-- 用协作版两组系数的位宽条件解除运算范围义务。 -/
theorem projective {A B w N : ℕ} (F : Recipe Q h K) (q : Q) (j : ZMod h)
    (hk : 0 < K) (odd : Odd n) (hr : F.rounds q = n.size/K)
    (sx : ∀ i, F.left q i ≤ 2*2^A) (sy : ∀ i, F.right q i ≤ 2*2^B)
    (lim : Degree.Projective.size h A B ≤ w) (high : n.size < w) (fit : w ≤ K*N)
    (small : A+2 ≤ K*(n.size/K)) : Safe F N n q j := by
  obtain ⟨_,_,width⟩ := Degree.Projective.Cancel.place hk fit high
  have info (i) := Degree.Projective.Cancel.distances odd.pos width high fit
    (Degree.Projective.Cancel.range (F.left q) (F.right q) sx sy lim i)
    (Degree.Projective.Cancel.range (F.left q) (F.right q) sx sy lim j)
  constructor
  · intro i
    rw [hr,← pow_mul]
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) small)
    rw [pow_add]
    have := sx i
    have : 0 < 2^A := by positivity
    omega
  · exact fun i => (info i).1
  · exact (info j).2.1
  · rw [hr]
    exact fun i => (info i).2.2.2.1
  · rw [hr]
    exact fun i => (info i).2.2.2.2

variable (d : Full K) (w : Mont.Ext K) (c : Binary K) (e : Parallel.Code h K)
  (s : Cell K ≃ Column (Shift.Cyclic.span K)) (F : Recipe Q h K) (j : ZMod h)
  (D H : ℕ)

def passes (n x : ℕ) :=
  decide (limbs n.size K = D) && allowed d w e F D H n x

def vote (n x : ℕ) :=
  let q := select d w F D n x
  let v := cyc (F.left q) (F.right q)
  Parallel.agree n v (v j)

def ticks (n x : ℕ) :=
  if passes d w e F D H n x then LucasBatch.price h K D H
  else LucasMove.price (Mont.wide K) K (limbs n.size K)

theorem route (hk : 16384 ≤ K) (big : 8*K ≤ n.size) (odd : Odd n)
    (good : passes d w e F D H n x = true → Safe F (D+H) n (select d w F D n x) j) :
    Runs (LucasBatch.program d w c e s F j id Cmd.halt D H)
      (LucasBatch.boot d w c e F Bool D H) []
      (stack (BitRace.Frame.ready d w (limbs n.size K) n x) []) []
      (TwoTests.ticks (ticks d w e F D H n x)
        (passes d w e F D H n x && vote d w F j D n x)) := by
  unfold ticks
  have hn := fits hk big
  cases hit : passes d w e F D H n x with
  | false =>
    simp only [Bool.false_eq_true,ite_false,Bool.false_and]
    rw [← Nat.add_zero (LucasMove.price _ _ _),← BitRace.Frame.timed_ticks]
    apply LucasBatch.stopped
    by_cases hd : limbs n.size K = D
    · right
      simpa [passes,hd] using hit
    exact .inl hd
  | true =>
    simp only [ite_true,Bool.true_and]
    have ok := good hit
    obtain ⟨hd,ha⟩ := Bool.and_eq_true _ _ |>.mp hit
    have eq : limbs n.size K = D := of_decide_eq_true hd
    rw [eq] at hn ⊢
    rw [← Nat.add_zero (LucasBatch.price _ _ _ _),← BitRace.Frame.timed_ticks]
    have := odd.pos
    apply LucasBatch.run d w c e s F j id Cmd.halt (by omega) odd (by omega) ha ok
    intro q v out _
    exact .halt rfl

variable {R : BitRace.Focus.Rewrite K} {len : ℕ → ℕ}

noncomputable def engine (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (good : ∀ n z, BitRace.Focus.live R M len n z →
      let x := BitRace.Marked.base (R.word n z)
      passes d w e F D H n x = true → Safe F (D+H) n (select d w F D n x) j) :
    BitRace.Focus.Engine d w R M len (LucasBatch.Place Q Bool h K D H) where
  L := LucasBatch.program d w c e s F j id Cmd.halt D H
  q := LucasBatch.boot d w c e F Bool D H
  yes n y := passes d w e F D H n (BitRace.Marked.base y) && vote d w F j D n (BitRace.Marked.base y)
  steps n y := ticks d w e F D H n (BitRace.Marked.base y)
  run n z live := route d w c e s F j D H hk (hm.trans live.1) live.2.1 (good n z live)

/-- 选择表可直接使用模数的剩余类；不把宿主预先读出的余数作为输入。 -/
def residues (m : ℕ) (f g : ℕ → Parallel.Vector h) (r : ℕ → ℕ) (ok : ℕ → Bool) :
    Recipe (BitRace.Frame.Watch.Info m) h K where
  seed := BitRace.Frame.Watch.init m
  observe := BitRace.Frame.Watch.readMod m d w
  admit q := ok q.1.val
  left q := f q.1.val
  right q := g q.1.val
  rounds q := r q.1.val

omit [NeZero h] in
theorem index (m : ℕ) (f g : ℕ → Parallel.Vector h) (r : ℕ → ℕ) (ok : ℕ → Bool)
    (hn : n < (2^K)^D) :
    (select d w (residues d w m f g r ok) D n x).1.val = n%m := by
  simp only [LucasBatch.select,residues,BitRace.Frame.ready,BitRace.Frame.Watch.init,
    BitRace.Frame.Watch.read_fold _ _ hn,one_mul,zero_add,ZMod.val_natCast]

/-- 判断为真还须核实系数来源等数学条件，方可交给跨模数汇合。 -/
theorem restricted [Fact h.Prime] [Nontrivial (ZMod n)]
    {A B : ℕ} (G : Degree.Piece n) (cp : n.Coprime h)
    (left : Degree.Projective.Represents G.left A (F.left (select d w F D n x)))
    (right : Degree.Projective.Represents G.right B (F.right (select d w F D n x)))
    (total : G.left.natDegree+G.right.natDegree = h.totient)
    (lu : IsUnit G.left.leadingCoeff) (ru : IsUnit G.right.leadingCoeff)
    (cut : Nat.gcd G.left.natDegree h.totient ∣ period n h)
    (yes : (passes d w e F D H n x && vote d w F j D n x) = true) : Restricts n h :=
  Parallel.accepted (F := G) cp left right total lu ru cut j ((Bool.and_eq_true _ _).mp yes).2

/-- 即使每个活跃字都进入宽帧，固定窗口仍有余量。只给此字长的时限。 -/
theorem budget19 {d : Full 16384} {w : Mont.Ext 16384}
    {e : Parallel.Code 19 16384} (F : Recipe Q 19 16384) (n x more : ℕ)
    (hn : n.size = 131072) (limit : more ≤ 10636499858) :
    2*131072+2*49153+6 + BitRace.Focus.Engine.pack 16384 131072 49153 +
      ticks d w e F 9 3 n x + more + 1 ≤ BitRace.CM.V 131072 := by
  have hc : 2*131072+2*49153+6 + BitRace.Focus.Engine.pack 16384 131072 49153 + 49153 =
      166318246 := by decide +kernel
  have hv : BitRace.CM.V 131072 = 11453802336 := by decide +kernel
  have hm : ticks d w e F 9 3 n x ≤ 651033384 := by
    unfold ticks
    split
    · exact LucasBatch.prices.2.2.2.2.le
    · rw [hn]
      decide +kernel
  omega

end BitRace.EF.Criterion.LucasWindow
