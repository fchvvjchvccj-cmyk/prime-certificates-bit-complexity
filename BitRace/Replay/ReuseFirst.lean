import BitRace.Replay.TripleJob
import BitRace.Replay.PrefixChain

/-! Reuse 首次成功请求的来历和长度。普通加法链可以共享、跳过复制并改换顺序。
    只有实际生成给定形式指数并实际付费时，才可调用相应的计时推论。 -/

namespace BitRace.ShortOrder.Prefix.Reuse

open Replay EF.Criterion EF.Criterion.LargeOrder Triples

variable {n a q b p C t : ℕ} {auth : ℕ → Bool} {l : List ℕ} {r : Report}

/-- 第一个请求的底数是 a。若需回验，第二个请求的底数是第一个结果。 -/
def First (n a q : ℕ) (r : Report) : Prop :=
  2 ≤ q ∧ q ∣ n-1 ∧ ∃ v, r.powers = (n-1)/q :: v ∧
    (a^((n-1)/q)%n = 1 ∨ q = 2 ∨ v.head? = some q)

theorem first_of_yes (hn : 2 < n) (yes : (test auth n a l).yes = true) :
    ∃ q, l.head? = some q ∧ First n a q (test auth n a l) := by
  have short : ¬ Long n 1 := fun h => by have := long_enough h; simp at this;omega
  rw [test] at yes ⊢
  split at yes
  next ok =>
    rw [ite_eq_left ok]
    rw [scan.eq_def,ite_eq_right (by decide : (1:ℕ) ≠ 0),ite_eq_right short] at yes ⊢
    split at yes
    next enough =>
      rw [ite_eq_left enough]
      cases l with
      | nil => contradiction
      | cons q rest =>
        simp only [Binary.value] at yes ⊢
        split at yes
        next valid =>
          have ge := valid.1
          have dv := valid.2.1
          have no : ¬ q ∣ 1 := fun h => by have := Nat.dvd_one.mp h;omega
          rw [ite_eq_left valid]
          rw [ite_eq_right no] at yes ⊢
          refine ⟨q,rfl,ge,dv,_,rfl,?_⟩
          by_cases hit : a^((n-1)/q)%n = 1
          · exact .inl hit
          by_cases two : q=2
          · exact .inr (.inl two)
          have allowed : auth q = true := by
            by_contra bad
            simp [hit,two,bad,withPower,withCheck,retain,reject] at yes
          exact .inr (.inr (by simp [hit,two,allowed,retain,withCheck,withPower]))
        contradiction
    contradiction
  contradiction

/-- 若实现显式求第一个商幂，且在需要时也按普通乘法求 v^q，
    就可将两条链连成同底数的形式指数表。这里不要求表中标签严格递增。 -/
def Ordinary (n a q : ℕ) (v : List ℕ) : Prop :=
  Chain v ∧ (n-1)/q ∈ v ∧
  (a^((n-1)/q)%n ≠ 1 → q ≠ 2 → (n-1)/q*q ∈ v)

theorem ordinary_length {v : List ℕ} (hp : p.Prime) (fst : First p a q r)
    (steps : Ordinary p a q v)
    (high : 2^target p.size 4 < orderOf (a : ZMod p)) :
    target p.size 4 ≤ v.length-1 := by
  have start := chain_limit steps.1 steps.2.1
  have eq := Nat.div_mul_cancel fst.2.1
  have pos : 0 < p-1 := by have := hp.one_lt;omega
  have lo : 0 < (p-1)/q := Nat.div_pos (Nat.le_of_dvd pos fst.2.1) (by have := fst.1;omega)
  have ord : orderOf (a : ZMod p) ≤ 2^(v.length-1+1) := by
    rw [pow_succ]
    by_cases hit : a^((p-1)/q)%p = 1
    · have z : a^((p-1)/q) ≡ 1 [MOD p] := by rwa [Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt]
      exact (Nat.le_of_dvd lo (orderOf_dvd_of_pow_eq_one (power_one_iff.mpr z))).trans
        (by omega)
    have : Fact p.Prime := ⟨hp⟩
    have nz : (a : ZMod p) ≠ 0 := by
      intro z
      rw [z,orderOf_zero] at high
      exact (Nat.not_lt_zero _) high
    have base := Nat.le_of_dvd pos (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz))
    by_cases two : q = 2
    · subst q
      omega
    have := chain_limit steps.1 (steps.2.2 hit two)
    omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (high.trans_le ord)
  omega

/-- 跳过固定比例的全宽写回。其余每个动作只收 b 步，忽略所有读取。 -/
theorem many_writes {i : ℕ} (hb : 2048 ≤ b) (hc : C ≤ b)
    (hi : target b 4 ≤ i) (paid : (i-b/13)*b ≤ t) :
    CM.U b+C < t ∧ CM.V b+C < t ∧ 15*b^2 < 23*t := by
  have hh : 35*b ≤ 52*(i-b/13)+52 := by unfold target at hi; omega
  have step := Nat.mul_le_mul_right b hh
  have big := Nat.mul_le_mul_right b hb
  have bound : 2*b^2+27*b < 3*t ∧ 15*b^2 < 23*t := by
    constructor <;> nlinarith only [step,big,paid,hb]
  have := CM.U_upper b
  have := CM.V_le_U b
  omega

theorem half_length {v : List ℕ} (hn : 2 < n) (ho : Odd n) (step : Chain v)
    (mem : (n-1)/2 ∈ v) : n.size ≤ v.length-1+2 := by
  have up := chain_limit step mem
  have h := Nat.odd_iff.mp ho
  apply Nat.size_le.mpr
  rw [pow_add]
  have : 1 ≤ 2^(v.length-1) := Nat.one_le_pow _ _ (by decide)
  omega

end BitRace.ShortOrder.Prefix.Reuse
