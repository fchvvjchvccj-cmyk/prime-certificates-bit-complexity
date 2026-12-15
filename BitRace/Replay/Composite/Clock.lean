import BitRace.Replay.Composite.Dispatch

namespace BitRace.Replay.Composite.Radix

open BitRace.Replay.Composite.Affine Columns
noncomputable section

/-- K 是固定块宽，b 是输入位数。每轮吞掉 2K 个二进制位。 -/
def blocks (K b : ℕ) := (b+K-1)/K
def height (K b : ℕ) := 2*K*blocks (2*K) b
def cost (K b f u : ℕ) := ticks (height K b) (blocks (2*K) b) f u
def base (K : ℕ) := 2^K

instance (K : ℕ) : NeZero (base K) := ⟨by unfold base; positivity⟩

variable {K b n f u : ℕ}

theorem bounds (hK : 0 < K) (hb : 0 < b) :
    1 ≤ blocks K b ∧ b ≤ K*blocks K b ∧ K*blocks K b < b+K := by
  have ht := Nat.div_add_mod (b+K-1) K
  have hr := Nat.mod_lt (b+K-1) hK
  unfold blocks
  exact ⟨Nat.div_pos (by omega) hK, by omega,by omega⟩

theorem storage (hK : 0 < K) (hn : 1 < n) (hf : 0 < f) (hu : n = f*u+1) :
    Valid (height K n.size) f u := by
  have hb : 0 < n.size := Nat.lt_size.mpr (by simpa using hn.le)
  have hw : n.size ≤ height K n.size := (bounds (by omega : 0 < 2*K) hb).2.1
  have h₀ : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu; omega)
  have h₁ : f < n := by have := Nat.le_mul_of_pos_right f h₀; omega
  have h₂ : u < n := by have := Nat.le_mul_of_pos_left u hf; omega
  have h₃ : n < 2^n.size := Nat.size_le.mp le_rfl
  have h₄ := h₃.trans_le (Nat.pow_le_pow_right (by decide) hw)
  exact ⟨hf,h₀,h₁.trans h₄,h₂.trans h₄,by omega⟩

theorem height_eq (K b : ℕ) : ((base K)^2)^(blocks (2*K) b) = 2^(height K b) := by
  rw [height,base,← pow_mul,← pow_mul,← mul_assoc,mul_comm K 2]

theorem stack_length (n f u : ℕ) : (stack n f u).length = 8*n := by
  have h (rs : List (Row (Fintype.card Reg))) : (pack rs).length = 8*rs.length := by
    induction rs with
    | nil => simp [pack]
    | cons r rs ih =>
      change (r.val ++ pack rs).length = _
      rw [List.length_append,ih,r.property.trans card_reg,List.length_cons]
      omega
  rw [stack,h,rows_len]

/-- 单次完整判别式加清理的预算，含短路与开方两条路径。 -/
theorem uniform_bound (hK : 0 < K) (hb : 2*K ≤ b) (f u : ℕ) :
    K * cost K b f u ≤ 759*b^2 := by
  have ⟨_,_,hh⟩ := bounds (show 0 < 2*K by omega) (by omega : 0 < b)
  have ht : 2*K*trips (blocks (2*K) b) f u ≤ 23*b := by
    have hr : trips (blocks (2*K) b) f u ≤ 9*blocks (2*K) b+5 := by
      unfold trips
      split <;> omega
    nlinarith [Nat.mul_le_mul_left (2*K) hr]
  have hl : 32*height K b+2 ≤ 66*b := by
    unfold height
    omega
  unfold cost ticks
  nlinarith only [Nat.mul_le_mul ht hl]

theorem share (hK : 9108 ≤ K) (hb : 2*K ≤ b) (f u : ℕ) :
    12*cost K b f u ≤ b^2 := by
  nlinarith [uniform_bound (by omega : 0 < K) hb f u,
    Nat.mul_le_mul_right (cost K b f u) hK]

/-- 独立于位数的表及地址。 -/
theorem finite {V : Type} [Fintype V] (K : ℕ) :
    ∃ k, ∃ e : Addr (Machine (base K) V) ≃ Fin (k+1),
      e (active (entry (program (base K)) V .init)) = 0 :=
  addresses _

variable {V : Type} [Fintype V] {size : ℕ}
  (e : Addr (Machine (base K) V) ≃ Fin (size+1))
  {L : V → Cmd V} {q : V} {tape : Bits} {t : Tree}

/-- 在已认证布局的入口，逐个燃料值刻画冻结核验机。
    命中不要求后端存在运行树。未命中从原帧继续，保留证书的所有位。 -/
theorem verify (hK : 0 < K) (hn : 1 < n) (hf : 0 < f) (hu : n = f*u+1)
    (back : ¬ Hit f u 0 → Runs L q tape (stack (height K n.size) f u) [] t)
    (c : Bits) (fuel : ℕ) :
    loop (compile e (runTable (base K) L q) false) false fuel
      (e (active (entry (program (base K)) V .init))) tape c (stack (height K n.size) f u) [] [] =
      let z : Tree := if result f u then .halt false else t
      if cost K n.size f u + z.time c + 1 ≤ fuel then some (z.accept c,[]) else none := by
  have hb : 0 < n.size := Nat.lt_size.mpr (by simpa using hn.le)
  have hr := compiled (B := base K) (one_lt_pow₀ (by decide : 1 < 2) hK.ne') (bounds (by omega : 0 < 2*K) hb).1
    (height_eq K n.size) (storage hK hn hf hu) back
  have ha (i : ℕ) (z : Tree) : (pad i z).accept c = z.accept c := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pad,Function.iterate_succ_apply',Tree.accept]; exact ih
  rw [hr.ver e c fuel,time,ha,add_comm _ (ticks _ _ _ _)]
  rfl

theorem hit_clock (L : V → Cmd V) (q : V) (tape : Bits)
    (hK : 0 < K) (hn : 1 < n) (hf : 0 < f) (hu : n = f*u+1) (hit : Hit f u 0)
    (c : Bits) (fuel : ℕ) :
    loop (compile e (runTable (base K) L q) false) false fuel
      (e (active (entry (program (base K)) V .init))) tape c (stack (height K n.size) f u) [] [] =
      if cost K n.size f u + 2 ≤ fuel then some (false,[]) else none := by
  rw [verify (L := L) (q := q) (t := .halt false) e hK hn hf hu (fun h => (h hit).elim)]
  simp only [result,Digits.test_iff,hit,↓reduceIte,Tree.time,Tree.accept,Bool.false_and]

end
end BitRace.Replay.Composite.Radix
