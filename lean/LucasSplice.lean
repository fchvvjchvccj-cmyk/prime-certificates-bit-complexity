import LucasBlendEnd

/-! 把连续同色时间段看成一行。下面只形式化配对表的拼接，
    从实际机器到此表的化约、表长估计与解析下界见研究笔记。 -/
namespace LucasSplice

variable {I R P A : Type}

/-- 按配对另一端的段号分桶。发送和接收均按发送顺序登记。 -/
structure Layout (I R P A : Type) where
  localOK : I → R → Prop
  send : P → R → I → List A
  recv : P → R → I → List A
  shape : P → I → I → Prop

def Valid (L : Layout I R P A) (x : I → R) : Prop :=
  (∀ i, L.localOK i (x i)) ∧
  (∀ p i j, L.send p (x i) j = L.recv p (x j) i) ∧
  (∀ p i j, L.send p (x i) j ≠ [] ↔ L.shape p i j)

def mix (red : I → Bool) (x y : I → R) (i : I) := if red i then x i else y i

/-- 同色边整束保留。异色边只记录有序负载，看不到被替换段的长度。 -/
theorem paste (L : Layout I R P A) (red : I → Bool) (x y : I → R)
    (hx : Valid L x) (hy : Valid L y)
    (cut : ∀ p i j, red i ≠ red j → L.send p (x i) j = L.send p (y i) j) :
    Valid L (mix red x y) := by
  refine ⟨fun i => ?_, fun p i j => ?_, fun p i j => ?_⟩
  · unfold mix
    split
    · exact hx.1 i
    · exact hy.1 i
  · cases a : red i <;> cases b : red j <;> simp only [mix,a,b,Bool.false_eq_true,ite_false,ite_true]
    · exact hy.2.1 p i j
    · exact (cut p i j (by simp [a,b])).symm.trans (hx.2.1 p i j)
    · exact (cut p i j (by simp [a,b])).trans (hy.2.1 p i j)
    · exact hx.2.1 p i j
  · unfold mix
    split
    · exact hx.2.2 p i j
    · exact hy.2.2 p i j

/-- 非交错性只看段号支撑。这里处理四个端点落在互异段内的情形。 -/
theorem separated [LT I] (L : Layout I R P A)
    (planar : ∀ p i j k l, i < j → j < k → k < l →
      L.shape p i k → L.shape p j l → False)
    {x : I → R} (hx : Valid L x) (p : P) {i j k l : I}
    (a : i < j) (b : j < k) (c : k < l)
    (s : L.send p (x i) k ≠ []) (t : L.send p (x j) l ≠ []) : False :=
  planar p i j k l a b c ((hx.2.2 p i k).mp s) ((hx.2.2 p j l).mp t)

/-- 数据相同的拼接轨迹具有同一完整输出。段内的时间戳不在假设之列。 -/
theorem uniqueRed {B : Type} (L : Layout I R P A) (red : I → Bool) (x y : I → R)
    (hx : Valid L x) (hy : Valid L y)
    (cut : ∀ p i j, red i ≠ red j → L.send p (x i) j = L.send p (y i) j)
    (data : I → R → B) (agree : ∀ i, red i = true → data i (x i)=data i (y i))
    (emit : I → R → List Bool)
    (det : ∀ z, Valid L z → (∀ i, data i (z i)=data i (y i)) →
      ∀ i, emit i (z i)=emit i (y i)) :
    ∀ i, red i = true → emit i (x i)=emit i (y i) := by
  have support : ∀ i, data i (mix red x y i)=data i (y i) := by
    intro i
    unfold mix
    split
    · exact agree i (by assumption)
    · rfl
  intro i hi
  simpa [mix,hi] using det _ (paste L red x y hx hy cut) support i

/-- 稠密诚实点、测试根数和图次数的阈值比较，参数均用自然数。 -/
theorem forceHeight {p H roots tests d q : ℕ}
    (hH : 0 < H) (shape : H^4 ≤ p) (small : q*tests*d < H)
    (mass : p ≤ q*roots*H) (cover : roots ≤ tests*d*H^2) : False := by
  have bound : H^4 ≤ (q*tests*d)*H^3 := calc
    _ ≤ p := shape
    _ ≤ q*roots*H := mass
    _ ≤ q*(tests*d*H^2)*H := by gcongr
    _ = _ := by ring
  have step : (q*tests*d)*H^3 < H*H^3 :=
    Nat.mul_lt_mul_of_pos_right small (by positivity)
  rw [show H^4=H*H^3 by ring] at bound
  exact (not_lt_of_ge bound) step

end LucasSplice
