import tools.e3.CarryUnit
import LucasWatch

/-! 正负一融合的末程检查。起点先检，命中即退出，未命中时精确跟踪余带。 -/
namespace BitRace.Replay.Composite.CarryTrap.Watch

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.EF.Criterion.LucasWatch
open BitRace.Marked.MontGuard LiveReuse

variable {n v d M j N K x c : ℕ} {z : Bits}

/-- 可用于任意奇素数幂的一次投影。仅在实际进入幂分支时说明末次回验失败。 -/
theorem final_check {q w : ℕ} (bad : Bad M n z) (eq : n-1 = w*q^(d+1)) :
    let y := (value n z : ZMod n)^w
    (∀ i ≤ d, y^(q^i) ≠ 1) ∧ y^(q^(d+1)) ≠ 1 := by
  intro y
  have no : y^(q^(d+1)) ≠ 1 := by
    unfold y
    rw [Ne,← pow_mul,← eq,← Nat.cast_pow,← Nat.cast_one (R := ZMod n),ZMod.natCast_eq_natCast_iff]
    exact fun h => bad.fail (Eq.trans h (Nat.mod_eq_of_lt (by have := bad.lt;have := bad.pos;omega)))
  refine ⟨fun i hi hit => no ?_,no⟩
  rw [show d+1=i+(d+1-i) by omega,pow_add,pow_mul,hit,one_pow]

theorem miss (h : (v : ZMod n)^(2^(d+1)) ≠ 1) : done (flags n v) = false := by
  have neg : ¬ v+1 ≡ 0 [MOD n] := by
    intro eq
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_one,Nat.cast_zero] at eq
    apply h
    rw [eq_neg_of_add_eq_zero_left eq,pow_succ',pow_mul];norm_num
  have pos : ¬ v ≡ 1 [MOD n] := by
    intro eq
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one] at eq
    exact h (by rw [eq,one_pow])
  simp [done,flags,neg,pos]

theorem entire (h : (v : ZMod n)^(2^(j+1+1)) ≠ 1) :
    used n v j = j+1 ∧ done (flags n (v^(2^(j+1)))) = false := by
  induction j generalizing v with
  | zero =>
    refine ⟨rfl,miss (d := 0) ?_⟩
    rw [Nat.cast_pow,← pow_mul,← pow_add];exact h
  | succ j ih =>
    have e : ((↑(v^2 : ℕ) : ZMod n))^(2^(j+1+1)) ≠ 1 := by
      rw [Nat.cast_pow,← pow_mul,← pow_succ'];exact h
    obtain ⟨a,b⟩ := ih e
    rw [used,miss e,ite_eq_right (by decide : ¬ false = true),a,pow_succ' 2 (j+1),pow_mul]
    exact ⟨by omega,b⟩

theorem drop (b : Bits) (j : ℕ) : (LucasSweep.tape j b).drop (j+1) = b := by
  unfold LucasSweep.tape
  induction j with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ,List.cons_append,List.drop_succ_cons];exact ih

theorem final_height (codec : LucasSweep.Codec K) (y : ℕ) (a b : Bits) :
    (stack (LucasSweep.ready codec N y n) a).length +
      ((LucasSweep.tape j b).drop (used n v j)).length =
      (3*K+2)*N+1+a.length + (j+1-used n v j)+b.length := by
  have len (s y n : ℕ) : (LucasSweep.ready codec s y n).length = s := by
    induction s generalizing y n with
    | zero => rfl
    | succ s ih => simp [LucasSweep.ready,ih]
  have h : 3*K+1+1 = 3*K+2 := by omega
  have := (used_le n v j).2
  rw [stack,List.length_append,Sweep.layout_length,len]
  simp only [List.length_append,List.length_cons,List.length_drop,
    LucasSweep.tape,List.length_replicate,LucasSweep.bits,h]
  omega

variable {S : Type} {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)}
    {ext : Mont.Ext 16384} {J : Dispatch.Job e ext M S}
    {codec : LucasSweep.Codec 16384} {ι : Place 16384 → S}
    {exit out : Verdict → S} {pre : ℕ} {a b : Bits} {tree : Tree}

theorem fused (hm : 131072 ≤ M) (live : Dispatch.reached 16384 M n z)
    (hc : c ≤ n.size) (many : 902 ≤ j+1)
    (bad : (v : ZMod n)^(2^(j+1+1)) ≠ 1)
    (width : N = limbs n.size 16384) (code : Wired J.L codec ι exit)
    (hg : ∀ f, J.L (exit f) = .getB (route (ι (beginAt 16384)) out f))
    (hx : x < 2*n) (rep : x ≡ (2^16384)^N*v [MOD n])
    (enter : Clock.Enters J n z (ι (beginAt 16384))
      (stack (LucasSweep.ready codec N x n) a) (LucasSweep.tape j b) pre)
    (tail : ∀ y, y < 2*n → y ≡ (2^16384)^N*v^(2^(j+1)) [MOD n] →
      Runs J.L (out (flags n (v^(2^(j+1))))) []
        (stack (LucasSweep.ready codec N y n) a) b tree) :
    ¬ J.Remaining n c := by
  subst N
  obtain ⟨hn,hr,hu⟩ := fit (by decide : 0 < 16384) live.2.1.pos
  have run := untilSign (u := []) (extra := j) (a := a) (b := b) (tree := tree)
    code hg (by decide) hn live.2.1 hr hu hx rep
    (by rw [(entire bad).1,drop];exact tail)
  have hh := Clock.join live enter run
  rw [timed_time,LucasSweep.total,(entire bad).1,mul_add,mul_one] at hh
  rw [show columns 16384 n = limbs n.size 16384 by rfl] at hh
  exact fun ok => Clock.too_many (hm.trans live.1) hc many (by omega) (ok z live)

/-- 逐字合并起点、实际循环次数、带尾和投影段，不预设任何 Job 的接线。 -/
theorem joint (hm : 131072 ≤ M) (lower : ℕ) :
    ∃ u, M ≤ u ∧ lower < (Escape.f u).size ∧
      let n := Escape.f u
      let z := Escape.Unit.zeros u
      let k := loss n.size
      let v := value n z ^ Escape.exponent u k % n
      ¬ n.Prime ∧ Semiprime.Late M n z ∧ gate (u+1) (2*u-1) = false ∧
      BitRace.PlusTrace.Strip.sieve (2^(u+1)) n = false ∧ n%4 = 1 ∧
      done (flags n v) = false ∧ 902 ≤ u-k ∧ 902 ≤ k ∧
      used n v (k-1) = k ∧ done (flags n (v^(2^k))) = false ∧
      ∀ b, (LucasSweep.tape (k-1) b).drop (used n v (k-1)) = b := by
  obtain ⟨u,zz,hh,np,g,r,late,_,_,_⟩ := Escape.Unit.family hm (lower+2^66)
  let n := Escape.f u
  let z := Escape.Unit.zeros u
  let k := loss n.size
  let v := value n z ^ Escape.exponent u k % n
  have high : 66 < n.size.size := Nat.lt_size.mpr (by unfold n;omega)
  have hk : 902 ≤ k := by unfold k loss;omega
  have room : 8*k ≤ u := (Escape.window (hm.trans zz) rfl).1
  have shape : n = 2^(u+1)*(2^(2*u-1)+1)+1 := Escape.shape (by omega)
  have mod4 : n%4 = 1 := by
    have h : 4 ∣ 2^(u+1) := pow_dvd_pow 2 (show 2 ≤ u+1 by omega)
    have he := h.trans (dvd_mul_right _ (2^(2*u-1)+1))
    omega
  have eq : n-1 = Escape.exponent u k * 2^(k+1) := by
    rw [shape,Nat.add_sub_cancel,Escape.exponent,mul_assoc,← pow_add,
      show u-k+(k+1)=u+1 by omega,mul_comm]
  have fail : (v : ZMod n)^(2^(k+1)) ≠ 1 := by
    unfold v
    rw [ZMod.natCast_mod,Nat.cast_pow]
    exact (final_check late.1 eq).2
  have run := entire (j := k-1) (v := v) (n := n) (by rw [Nat.sub_add_cancel (by omega)];exact fail)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at run
  refine ⟨u,zz,by omega,np,late,g,r,mod4,miss fail,by omega,hk,run.1,run.2,fun b => ?_⟩
  rw [run.1]
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using drop b (k-1)

end BitRace.Replay.Composite.CarryTrap.Watch
