import LucasEnds

/-! 九列动态入口与等价的保帧短路径。未命中仍需交给其他程序。 -/
namespace BitRace.EF.Criterion.LucasNineteen
open BitRace.Replay Sweep BitRace.PowerClass Shift.Cyclic Shift.Packed
open LucasNorm LucasEnds BitRace.Frame.Watch
open LucasSweep (Full)
variable {K n x : ℕ} {S : Type} {u a b : Bits} {tree : Tree}
  (d : Full K) (w : Mont.Ext K)

noncomputable def recipe : LucasBatch.Recipe (Memory K) 19 K where
  seed := start K
  observe := scan d w
  admit := admit
  left q := slots (value q) (rootX q) (rootY q)
  right q := slots (value q) (-(rootX q:ℤ)) (rootY q)
  rounds _ := 8

def key (n x : ℕ) := memory d w n x

theorem actual (hn : n < (2^K)^9) (hit : admit (key d w n x) = true) :
    let q := key d w n x
    Valid n (rootX q) (rootY q) ∧ value q = n := by
  have h := (valid d w hn).mp hit
  exact ⟨h.2,recovered d w hn h.1⟩

theorem sound (hn : n < (2^K)^9) (hit : admit (key d w n x) = true) (j : ZMod 19) :
    LucasWindow.vote d w (recipe d w) j 9 n x = true ∧ Restricts n 19 := by
  obtain ⟨hv,he⟩ := actual d w hn hit
  let q := key d w n x
  change Parallel.agree n (cyc (slots (value q) (rootX q) (rootY q))
    (slots (value q) (-↑(rootX q)) (rootY q))) (cyc (slots (value q) (rootX q) (rootY q))
    (slots (value q) (-↑(rootX q)) (rootY q)) j) = true ∧ _
  rw [show value q = n from he]
  exact correct hv j

theorem safe (hk : 0 < K) (odd : Odd n) (lo : 8*K ≤ n.size) (hi : n.size+12 ≤ 9*K)
    (hn : n < (2^K)^9) (hit : admit (key d w n x) = true) (j : ZMod 19) :
    LucasBatch.Safe (recipe d w) 9 n (key d w n x) j := by
  obtain ⟨hv,he⟩ := actual d w hn hit
  let : Fact (1 < n) := ⟨hv.large⟩
  let q := key d w n x
  have r : n.size/K = 8 :=
    Nat.div_eq_of_lt_le lo (by rw [show 8+1=9 by decide];omega)
  apply LucasWindow.projective (A := bitsFor n) (B := bitsFor n) (w := n.size+12)
    (recipe d w) q j hk odd r.symm
  · change ∀ i, slots (value q) (rootX q) (rootY q) i ≤ _
    rw [show value q = n from he]
    exact (represents hv.norm _ (.inl rfl) (units hv)).1
  · change ∀ i, slots (value q) (-↑(rootX q)) (rootY q) i ≤ _
    rw [show value q = n from he]
    exact (represents hv.norm _ (.inr rfl) (units hv)).1
  · unfold Degree.Projective.size bitsFor
    rw [show Nat.size 19 = 5 by decide]
    omega
  · omega
  · omega
  · rw [r]
    unfold bitsFor
    omega

variable (c : LucasTemplate.Binary K) (e : Parallel.Code 19 K)
    (s : Cell K ≃ Column (Shift.Cyclic.span K)) (j : ZMod 19)

/-- 真路径交出真实卷积工作区，后继可使用已证明的局部约束。 -/
theorem loaded (hk : 0 < K) (odd : Odd n) (lo : 8*K ≤ n.size) (hi : n.size+12 ≤ 9*K)
    (hn : n < (2^K)^9) (hit : admit (key d w n x) = true) (go : Bool → S) (L : S → Cmd S)
    (r : let q := key d w n x
         let v := cyc ((recipe d w).left q) ((recipe d w).right q)
         Restricts n 19 → ∀ out, Parallel.View e s out 9
           (Parallel.rest K n (v j) 1 v) (v j) n 0 →
           Runs L (go true) u (stack out a) b tree) :
    Runs (LucasBatch.program d w c e s (recipe d w) j go L 9 0)
      (LucasBatch.boot d w c e (recipe d w) S 9 0) u
      (stack (BitRace.Frame.ready d w 9 n x) a) b (timed (LucasBatch.price 19 K 9 0) tree) := by
  have ok : LucasBatch.allowed d w e (recipe d w) 9 0 n x = true :=
    (Bool.and_eq_true _ _).mpr ⟨hit,decide_eq_true (show 0 < 8 ∧ 8 < 9+0 by omega)⟩
  apply LucasBatch.run d w c e s (recipe d w) j go L hk odd hn ok (safe d w hk odd lo hi hn hit j)
  intro q v out hv
  have h := sound d w hn hit j
  have eq : Parallel.agree n v (v j) = true := h.1
  rw [eq]
  exact r h.2 out hv

theorem missed (hit : admit (key d w n x) = false) (go : Bool → S) (L : S → Cmd S) :
    Runs (LucasBatch.program d w c e s (recipe d w) j go L 9 0)
      (LucasBatch.boot d w c e (recipe d w) S 9 0) u
      (stack (BitRace.Frame.ready d w 9 n x) a) b
      (timed (LucasMove.price (Mont.wide K) K 9) (.halt false)) := by
  apply LucasBatch.stopped
  right
  change (admit (key d w n x) && _) = false
  rw [hit,Bool.false_and]

/-- 只要局部结论时可以保留原帧。两出口均交给调用者。 -/
theorem shortcut (hn : n < (2^K)^9) (go : Bool → S) {L : S → Cmd S}
    (r : (admit (key d w n x) = true → Restricts n 19) →
      Runs L (go (admit (key d w n x))) u (stack (BitRace.Frame.ready d w 9 n x) a) b tree) :
    Runs (table (act (plain (scan d w))) (go ∘ admit) L) (.inl (.enter false (start K))) u
      (stack (BitRace.Frame.ready d w 9 n x) a) b (timed (Sweep.cost (Mont.wide K) 9) tree) := by
  rw [← LucasBatch.frameSize d w 9 n x]
  apply observe
  exact r fun h => (sound d w hn h 0).2

theorem costs :
    LucasBatch.price 19 16384 9 0 = 385901346 ∧
    Sweep.cost (Mont.wide 16384) 9 = 2949196 ∧
    LucasMove.price (Mont.wide 16384) 16384 9 = 884765 := by decide +kernel

end BitRace.EF.Criterion.LucasNineteen
