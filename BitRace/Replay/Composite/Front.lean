import BitRace.Replay.Composite.Checked

namespace BitRace.Replay.Composite.Radix.Pre

open BitRace.Replay.Composite.Affine Columns
noncomputable section

variable {K b B n N f k : ℕ} [NeZero B] {V : Type} [Fintype V]

theorem width : Fintype.card R = 9 := by unfold R; rw [Fintype.card_option,card_reg]

def packet (N n f u : ℕ) : Bits := pack (rows N (save n (input f u)))

abbrev StatePC (B : ℕ) [NeZero B] (V : Type) [Fintype V] := State (machine B) V

def table (B : ℕ) [NeZero B] (L : V → Cmd V) (q : V) :=
  control (machine B) L (fun s => target B L q s.2)

def cost (K b n f : ℕ) := passes (blocks (2*K) b) n f * (36*height K b+2)

theorem finite (K : ℕ) :
    ∃ m, ∃ e : Addr (StatePC (base K) V) ≃ Fin (m+1),
      e (active (entry (machine (base K)) V (true,.init))) = 0 :=
  addresses _

theorem valid (hK : 0 < K) (hf : 0 < f) (hl : f < n) :
    n < 2^height K n.size ∧ Valid (height K n.size) f ((n-1)/f) := by
  have hb : 0 < n.size := Nat.lt_size.mpr (by simp; omega)
  have hw : n.size ≤ height K n.size := (bounds (by omega : 0 < 2*K) hb).2.1
  have h₀ : n < 2^n.size := Nat.size_le.mp le_rfl
  have hn := h₀.trans_le (Nat.pow_le_pow_right (by decide) hw)
  have ht := Nat.div_add_mod (n-1) f
  exact ⟨hn,hf,Nat.div_pos (by omega) hf,hl.trans hn,
    (Nat.div_le_self _ _).trans_lt (by omega),by omega⟩

theorem uniform_bound (hK : 0 < K) (hb : 2*K ≤ b) (n f : ℕ) :
    K * cost K b n f ≤ 1147*b^2 := by
  have ⟨_,_,hh⟩ := bounds (by omega : 0 < 2*K) (by omega : 0 < b)
  have ht : 2*K*passes (blocks (2*K) b) n f ≤ 31*b := by
    have hr : passes (blocks (2*K) b) n f ≤ 12*blocks (2*K) b+7 := by
      unfold passes trips
      split <;> first | omega | split <;> omega
    nlinarith [Nat.mul_le_mul_left (2*K) hr]
  have hl : 36*height K b+2 ≤ 74*b := by
    unfold height
    omega
  unfold cost
  nlinarith only [Nat.mul_le_mul ht hl]

theorem share (hK : 13764 ≤ K) (hb : 2*K ≤ b) (n f : ℕ) :
    12*cost K b n f ≤ b^2 := by
  nlinarith [uniform_bound (by omega : 0 < K) hb n f,
    Nat.mul_le_mul_right (cost K b n f) hK]

theorem budget (hK : 13764 ≤ K) (hb : 2*K ≤ b) (n f : ℕ)
    {other : ℕ} (ht : 12*other ≤ 7*b^2) : cost K b n f + other < CM.V b := by
  nlinarith only [ht,share hK hb n f,CM.two_sq_lt_three_V (show 2048 ≤ b by omega)]

variable {L : V → Cmd V} {q : V} {tape : Bits} {t : Tree}

theorem compiled (hb : 1 < B) (hk : 0 < k) (he : (B^2)^k = 2^N)
    (hn : n < 2^N) (hl : f < n) (h : Valid N f ((n-1)/f))
    (back : output n f = false → Runs L q tape (packet N n f ((n-1)/f)) [] t) :
    Runs (table B L q) (entry (machine B) V (true,.init)) tape (packet N n f 0) []
      (pad (passes k n f * (36*N+2)) (if output n f then .halt false else t)) := by
  obtain ⟨x,hp,hc⟩ := path hb hk he hn hl h
  have hw : 0 < Fintype.card R := by rw [width]; decide
  have ht : 1 ≤ passes k n f := by unfold passes; omega
  rw [show 36*N+2 = 4*Fintype.card R*N+2 by rw [width],← Nat.sub_add_cancel ht]
  apply hp.dispatch hw hc (fun s => target B L q s.2)
  cases hres : output n f with
  | true => exact .inl ⟨rfl,rfl⟩
  | false => exact .inr ⟨q,rfl,back hres⟩

variable {size : ℕ} (e : Addr (StatePC (base K) V) ≃ Fin (size+1))

/-- 仅预装 n 和 F。除不尽与判别式未命中时都保留原数、候选和商。 -/
theorem verify (hK : 0 < K) (hf : 0 < f) (hl : f < n)
    (back : output n f = false →
      Runs L q tape (packet (height K n.size) n f ((n-1)/f)) [] t)
    (c : Bits) (fuel : ℕ) :
    loop (compile e (table (base K) L q) false) false fuel
      (e (active (entry (machine (base K)) V (true,.init)))) tape c
      (packet (height K n.size) n f 0) [] [] =
      let z : Tree := if output n f then .halt false else t
      if cost K n.size n f + z.time c + 1 ≤ fuel then some (z.accept c,[]) else none := by
  have hb : 0 < n.size := Nat.lt_size.mpr (by simp; omega)
  obtain ⟨hn,h⟩ := valid hK hf hl
  have hr := compiled (B := base K) (one_lt_pow₀ (by decide : 1 < 2) hK.ne') (bounds (by omega : 0 < 2*K) hb).1
    (height_eq K n.size) hn hl h back
  have ha (i : ℕ) (z : Tree) : (pad i z).accept c = z.accept c := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pad,Function.iterate_succ_apply',Tree.accept]; exact ih
  rw [hr.ver e c fuel,time,ha,add_comm _ (passes _ _ _ * _)]
  rfl

theorem reject (L : V → Cmd V) (q : V) (tape : Bits)
    (hK : 0 < K) (hf : 0 < f) (hl : f < n) (hit : output n f = true)
    (c : Bits) (fuel : ℕ) :
    loop (compile e (table (base K) L q) false) false fuel
      (e (active (entry (machine (base K)) V (true,.init)))) tape c
      (packet (height K n.size) n f 0) [] [] =
      if cost K n.size n f + 2 ≤ fuel then some (false,[]) else none := by
  rw [verify (L := L) (q := q) (t := .halt false) e hK hf hl
    (fun h => by simp [hit] at h)]
  simp only [hit,↓reduceIte,Tree.time,Tree.accept,Bool.false_and]

end
end BitRace.Replay.Composite.Radix.Pre
