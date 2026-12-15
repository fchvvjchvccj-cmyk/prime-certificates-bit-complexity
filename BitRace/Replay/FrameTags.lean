import BitRace.Replay.FrameDigest
import BitRace.Replay.MirrorMod
import RaceCrossTag

/-! 同一模数同时给出双向筛的余数、两侧截断三进深度和前驱的额外深度。
    即使 n 模 4 余 1，六分之一幂分支仍可使用 n−1 的三进深度。 -/

namespace BitRace.Frame.Watch

open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit EF.Criterion.Mont Replay
open PlusTrace

def wheel (B : ℕ) := 120*3^B
instance (B : ℕ) : NeZero (wheel B) := ⟨by unfold wheel; positivity⟩

abbrev Fields := ℕ × ℕ × ℕ

def fields (B n : ℕ) : Fields :=
  (n%120,if n%2=1 then Lift.depth B (n-1) else 0,Lift.depth B ((n+1)/4))

theorem values (B n : ℕ) : fields B (n%wheel B) = fields B n := by
  have hm : n%wheel B ≡ n [MOD wheel B] := Nat.mod_modEq _ _
  have h₁ : n%wheel B%120=n%120 := hm.of_dvd (dvd_mul_right _ _)
  have h₂ : n%wheel B%2=n%2 := hm.of_dvd ((show 2 ∣ 120 by decide).trans (dvd_mul_right _ _))
  have h₃ := hm.of_dvd (show 3^B ∣ wheel B from dvd_mul_left _ _)
  have h₄ := (hm.add_right 1).of_dvd (show 3^B*4 ∣ wheel B from ⟨30,by unfold wheel;ring⟩)
  unfold fields
  rw [h₁,h₂]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · dsimp only
    split
    · exact Lift.Read.depth_eq (Nat.ModEq.sub_right (by omega) (by omega) h₃)
    · rfl
  · apply Lift.Read.depth_eq
    change (n%wheel B+1)/4%3^B = (n+1)/4%3^B
    rw [← Nat.mod_mul_left_div_self,← Nat.mod_mul_left_div_self (n+1),
      show (n%wheel B+1)%(3^B*4)=(n+1)%(3^B*4) from h₄]

theorem fifth (B n : ℕ) :
    Cross.Read.cut B (n%wheel B) = Cross.Read.cut B n := by
  apply Fin.ext
  exact (Nat.mod_modEq _ _).of_dvd (show Cross.Read.modulus B ∣ wheel B from
    ⟨15,by unfold Cross.Read.modulus wheel; ring⟩)

theorem route_exact (B n : ℕ) :
    Cross.Read.tagged n (Cross.Read.cut B (n%wheel B)) = Cross.test B n := by
  rw [fifth,Cross.Read.exactTag]

variable {K B N n y t X : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
    {d : Mont.Ext K} {S : Type} {L : S → Cmd S} {u a b : Bits} {tree : Tree}

/-- 在原始整数带上，附加的有限状态不会改变高位在顶的出栈约定。 -/
theorem tape [NeZero K] (hk : 5 ≤ K) (go : Fields → Bool → S)
    (next : Runs L (go (fields B n) (Mirror.long n.bits)) [] n.bits.reverse [] tree) :
    Runs (Mirror.router (wheel B) K L (fun r => go (fields B r))) ((0,1),.inl .first)
      n.bits [] [] (timed (Mirror.clock K n.bits) tree) := by
  apply Mirror.dispatch hk
  rwa [values]

/-- 从已复位的真实交错帧开始。A 栈原样保留，B 栈与整数带均为空。 -/
theorem frame (go : Fields → S) (hn : n < (2^K)^N)
    (next : Runs L (go (fields B n)) [] (stack (ready e d N n X) []) [] tree) :
    Runs (table (act (plain (readMod (wheel B) e d))) (exit (fun r => go (fields B r))) L)
      (.inl (.enter false (init (wheel B)))) [] (stack (ready e d N n X) []) []
      (timed (Sweep.cost (wide K) N) tree) := by
  apply extract _ _ hn
  rwa [values]

/-- 可以重新编译前端时，原比较复位的同一次往返给出所有字段。 -/
theorem fused (go : Bool → Fields → S) (hn : n < (2^K)^N)
    (ht : t < (2^K)^N) (hx : X < (2^K)^N)
    (next : Runs L (go (decide (t=X)) (fields B n)) u (stack (ready e d N n X) a) b tree) :
    Runs (table (act (watch (Marked.MontGuard.restore e d) (readMod (wheel B) e d)))
      (branch (fun v r => go v (fields B r))) L)
      (.inl (.enter false (true,init (wheel B)))) u (stack (sheet e d N 0 y n t 0 X) a) b
      (timed (Sweep.cost (wide K) N) tree) := by
  apply combined _ _ hn ht hx
  rwa [values]

end BitRace.Frame.Watch
