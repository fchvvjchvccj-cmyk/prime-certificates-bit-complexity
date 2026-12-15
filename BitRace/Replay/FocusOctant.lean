import BitRace.Replay.FocusOriginal
import BitRace.Replay.FocusMass
import BitRace.Replay.OctantFrozen

/-! 低三位置为模数所选目标，完整字仍保留三次选择。只执行改写后的前筛。
    所有原来选中的字都是不动点，故其合数迟拒路径不会消失。 -/

namespace BitRace.Octant.Trial

open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Dispatch Marked.MontGuard Focus Finset

variable {K M p n c : ℕ} {S : Type} {hk : 6 ≤ K}
    {e : Lane K ≃ Column (MulDigit.width K)} {f : Target K} {z : Bits}
    (T : Trial e hk f M S) (large : 16384 ≤ K) (big : 8*K ≤ M)


theorem stable (sel : pick f n z = true) (len : 3 ≤ z.length) :
    Focus.replace (goal f) n z = z := by
  have showWord := exposes z len
  rw [pick,decide_eq_true_eq] at sel
  rw [sel] at showWord
  exact showWord.symm

include large big in
theorem forward_live (front : Focus.live (Focus.set hk (goal f)) M WordScan.width n z) :
    reached K M n (Focus.replace (goal f) n z) := by
  obtain ⟨hb,ho,len,no⟩ := front
  refine ⟨hb,ho,?_,no⟩
  have wide : 3 ≤ z.length := by
    rw [len,WordScan.width];omega
  rw [Focus.replace,List.length_append,(goal _ _).property,List.length_drop]
  omega

include large big in
theorem undo (path : reached K M n z) (sel : pick f n z = true) :
    Focus.live (Focus.set hk (goal f)) M WordScan.width n z := by
  have size := path.1
  have lo := path.2.2.1
  have wide : 3 ≤ z.length := by rw [lo,WordScan.width];omega
  refine ⟨size,path.2.1,lo,?_⟩
  change Frame.reject K n (Marked.base (Focus.replace (goal f) n z)) = false
  rw [stable sel wide,path.2.2.2]

def focused (major : 16384 ≤ K) (many : 8*K ≤ M) :
    Focus.Engine e (codec e hk f) (Focus.set hk (goal f)) M WordScan.width S where
  L := T.L
  q := T.q
  yes := T.yes
  steps := T.steps
  run n z path := T.run n _ (forward_live major many path) (hit f n z)

theorem focus_safe (ok : T.Safe) :
    (T.focused large big).Safe :=
  fun n z h yes => ok n _ (forward_live large big h) (hit f n z) yes

theorem focus_due (c : ℕ) :
    (T.focused large big).Due baseFee n c ↔
    ∀ z, reached K M n z → pick f n z = true →
      fixed K n.size+T.steps n z+1 ≤ CM.V n.size+c+WordScan.width n.size := by
  have bill := Focus.paid K n.size
  constructor
  · intro cost z path sel
    have size := path.1
    have lo := path.2.2.1
    have wide : 3 ≤ z.length := by rw [lo,WordScan.width];omega
    have a := cost z (undo (hk := hk) large big path sel)
    change baseFee n.size+Focus.Engine.pack K n.size (WordScan.width n.size)+
      T.steps n (Focus.replace (goal f) n z)+1 ≤ CM.V n.size+c at a
    rw [stable sel wide] at a
    omega
  · intro cost z path
    have a := cost _ (forward_live large big path) (hit f n z)
    change baseFee n.size+Focus.Engine.pack K n.size (WordScan.width n.size)+
      T.steps n (Focus.replace (goal f) n z)+1 ≤ CM.V n.size+c
    omega

theorem focus_good (hb : M ≤ p.size) {k : ℕ} (risk : T.Risk p (k*8)) :
    (T.focused large big).Good p k := by
  intro D len bad
  have wide : 3 ≤ WordScan.width p.size := by unfold WordScan.width;omega
  apply Focus.pull (f := goal f) (n := p) wide len
  apply risk
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [Focus.replace,List.length_append,(goal _ _).property,List.length_drop,len x hx]
    omega
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact hit f p x
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rintro ⟨path,yes⟩
    exact bad x hx ⟨⟨hb,path.2.1,len x hx,path.2.2.2⟩,yes⟩

end BitRace.Octant.Trial
