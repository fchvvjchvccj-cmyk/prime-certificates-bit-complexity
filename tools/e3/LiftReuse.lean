import tools.e3.LiveReuse

/-! 采用三幂提升的前驱恒等式。对任意缩放抽样字保留零因子上的立方回退。 -/
namespace BitRace.Replay.Composite.LiftReuse

open BitRace.ShortOrder BitRace.ShortOrder.Prefix BitRace.EF.Criterion
open BitRace.EF.Criterion.LargeOrder

variable {n a r m i : ℕ}

/-- 弱根先行。强根只能用于负一捷径，其余情形需要保留实际立方。 -/
def finish (n r : ℕ) :=
  if r = n-1 then n-1
  else if (r^2+1)%n = r then n-1
  else r^3%n

theorem negative (hn : 1 < n) (h : r = n-1 ∨ (r^2+1)%n = r) :
    r^3%n = n-1 := by
  have ht : (↑(n-1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub hn.le,Nat.cast_one,ZMod.natCast_self,zero_sub]
  have he : (r : ZMod n)^3 = -1 := by
    rcases h with hw|hs
    · rw [hw,ht]; norm_num
    · have hl : r < n := hs ▸ Nat.mod_lt _ (by omega : 0 < n)
      have hm : r^2+1 ≡ r [MOD n] := by rw [Nat.ModEq,Nat.mod_eq_of_lt hl,hs]
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at hm
      linear_combination ((r : ZMod n)+1)*hm
  have hh : r^3 ≡ n-1 [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,he,ht]
  rwa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : n-1 < n)] at hh

theorem exact_cube (hn : 1 < n) : finish n r = r^3%n := by
  unfold finish
  split
  next h => exact (negative hn (.inl h)).symm
  split
  next h => exact (negative hn (.inr h)).symm
  rfl

def part (n a : ℕ) := (Binary.compute n a ((n-1)/6)).1

theorem recover (hn : 1 < n) (hd : 6 ∣ n-1) :
    finish n (part n a) = a^((n-1)/2)%n := by
  rw [exact_cube hn,part,Binary.value,← Nat.pow_mod,← pow_mul,
    show (n-1)/6*3 = (n-1)/2 by omega]

/-- 短幂后续算的实际参数。报告不把立方的模乘当作免费操作。 -/
def resume (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) : Report :=
  let v := finish n (part n a)
  if v = 1 then Reuse.scan auth n a l ((n-1)/2) 1 1 true
  else Reuse.retain auth n 2 v false fun _ =>
    Reuse.scan auth n a l (n-1) 2 (accumulate n 1 v) true

def test (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) :=
  withPower ((n-1)/6) (resume auth n a l)

/-- 旧报告的首个指数由半幂改成六分之一幂。其他字段逐字相同。 -/
theorem report (hb : 5 ≤ n.size) (ha : 0 < a) (lt : a < n) (hd : 6 ∣ n-1)
    (auth : ℕ → Bool) (l : List ℕ) :
    Reuse.test auth n a (2::l) = withPower ((n-1)/2) (resume auth n a l) := by
  have hn : 1 < n := by omega
  have small : ¬ Long n 1 := by unfold Long; rw [Nat.size_one]; omega
  have high : Long n (n-1) := by
    unfold Long
    have := Binary.pred_size hn
    omega
  have h2 : 2 ∣ n-1 := by omega
  rw [Reuse.test,ite_eq_left ⟨ha,lt⟩,Reuse.scan,
    ite_eq_right (by decide : (1:ℕ) ≠ 0),ite_eq_right small,ite_eq_left high]
  simp [h2,resume,recover hn hd,Binary.value]

theorem failed {z : Bits} (hm : 131072 ≤ m) (h : LiveReuse.Bad m n z)
    (hd : 6 ∣ n-1) (auth : ℕ → Bool) (l : List ℕ) :
    test auth n (LiveReuse.value n z) l = ⟨false,[(n-1)/6],[],none⟩ := by
  have hb := h.live.1
  have old := LiveReuse.half h hm auth (fun _ => l)
  rw [LiveReuse.requests,report (by omega) h.pos h.lt hd] at old
  unfold test
  cases he : resume auth n (LiveReuse.value n z) l
  rw [he] at old
  simp [withPower] at old ⊢
  exact old

theorem budget (hb : 300 ≤ n.size) (hd : 6 ∣ n-1) {v : List ℕ}
    (hv : Chain v) (hi : v[i]? = some ((n-1)/6)) {T : ℕ}
    (hw : n.size*(i-n.size/3) ≤ T) : 15*n.size^2 < 23*T := by
  have hn := Nat.lt_size.mp (show n.size-1 < n.size by omega)
  have hp : 2 ∣ 2^(n.size-1) := dvd_pow_self _ (by omega)
  have he : 2^(n.size-1) ≤ 2^(i+3) := by
    have := hv.exponent_le _ _ hi
    rw [pow_add]
    norm_num
    omega
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  have hl : 15*n.size < 23*(i-n.size/3) := by omega
  have hh := Nat.mul_lt_mul_of_pos_left hl (by omega : 0 < n.size)
  nlinarith only [hh,hw]

open BitRace.Marked.MontGuard BitRace.EF.Criterion.Mont BitRace.EF.Criterion.MulDigit
open BitRace.EF.Criterion.Sweep

/-- 在恢复帧对应的实际缩放底数上，首请求之外的整个报告保持一致。 -/
theorem on_frame {z : Bits} (hm : 131072 ≤ m) (h : Dispatch.reached 16384 m n z)
    (hd : 6 ∣ n-1) (auth : ℕ → Bool) (l : List ℕ) :
    Reuse.test auth n (LiveReuse.value n z) (2::l) =
      withPower ((n-1)/2) (resume auth n (LiveReuse.value n z) l) := by
  obtain ⟨hb,ho,hz,_⟩ := h
  have : NeZero n := ⟨ho.pos.ne'⟩
  have cr : (LiveReuse.radix n).Coprime n := by
    unfold LiveReuse.radix
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr ho
  have ha : Marked.base z ≡ LiveReuse.value n z*LiveReuse.radix n [MOD n] := represented ho.pos cr
  have ht := Frame.raw_base (by omega : 2048 ≤ n.size) hz
  refine report (a := LiveReuse.value n z) (by omega) ?_ (ZMod.val_lt _) hd auth l
  by_contra! he
  rw [Nat.ModEq,Nat.mod_eq_of_lt ht.2,show LiveReuse.value n z = 0 by omega,zero_mul,Nat.zero_mod] at ha
  exact ht.1.ne' ha

/-- 在工作轨和常驻轨都已装入相同短幂余数时，平方再乘一次的真实费用。 -/
theorem cube {K N Z y : ℕ} {S : Type} {P : S → Cmd S} {s t : S}
    {e : Lane K ≃ Column (MulDigit.width K)} {d : Ext K} {u A B : Bits} {tree : Tree}
    (h : Path P e d [false,true] s t) (hN : 0 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N)
    (hz : Z < 2*n) (hr : Represents K N n r 1 Z)
    (next : ∀ w, w < 2*n → w < Z+n → Represents K N n r 3 w →
      Runs P t u (stack (sheet e d N 0 Z n w 0 Z) A) B tree) :
    Runs P s u (stack (sheet e d N 0 y n Z 0 Z) A) B
      (timed (2*((N+1)*((20*K+8)*N+4))) tree) := by
  have cost_eq : stepCost K N = (N+1)*((20*K+8)*N+4) := by
    unfold stepCost wide cost
    ring
  rw [← cost_eq]
  exact last_mul (ops := [false]) h hN ho hR hz hr hz hr next

end BitRace.Replay.Composite.LiftReuse
