import BitRace.Replay.Remember

/-! 普通加法链的实现下界。请求只给出指数，收费假设由调用者另行提供。 -/

namespace BitRace.ShortOrder.Prefix

open Replay WordScan EF.Criterion

variable {n a K N t C d : ℕ} {v xs : List ℕ}

/-- 可以共享和缓存任意中间结果，只要求确实从指数一构造消去幂。 -/
def Built (n a : ℕ) (xs v : List ℕ) : Prop :=
  Chain v ∧ ∀ d ∈ xs, a^d ≡ 1 [MOD n] → d ∈ v

theorem chain_limit (h : Chain v) (mem : d ∈ v) : d ≤ 2^(v.length-1) := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  have := (List.getElem?_eq_some_iff.mp hi).choose
  exact (h.exponent_le _ _ hi).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem PaidPower.steps (big : PaidPower n a xs) (chain : Built n a xs v) :
    (n.size+1)/2 ≤ v.length-1 ∧ orderOf (a : ZMod n) ≤ 2^(v.length-1) := by
  obtain ⟨d,mem,large,unit⟩ := big
  have low := Nat.lt_size.mp large
  have hi := chain_limit chain.1 (chain.2 d mem unit)
  have pos : 0 < d := lt_of_lt_of_le (by positivity) low
  exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (low.trans hi),
    (Nat.le_of_dvd pos (orderOf_dvd_of_pow_eq_one (power_one_iff.mpr unit))).trans hi⟩

theorem square_slack (hb : 65 ≤ n) (hc : C ≤ n) (pay : n^2 ≤ t) :
    CM.V n + C < t ∧ CM.U n + C < t := by
  have := CM.U_lt_mul_pred hb
  rw [Nat.mul_sub,Nat.mul_one,← sq] at this
  have := CM.V_lt_U hb
  omega

theorem PaidPower.mont (h : PaidPower n a xs) (chain : Built n a xs v)
    (hk : 0 < K) (hR : 4*n ≤ (2^K)^N) (hb : 65 ≤ n.size)
    (fit : K ≤ 10*n.size) (hc : C ≤ n.size)
    (pay : (v.length-1)*Mont.action K N ≤ t) :
    CM.V n.size + C < t ∧ CM.U n.size + C < t := by
  have len := (h.steps chain).1
  have hn : 0 < n := by have := Mont.big hb; omega
  refine square_slack hb hc (Nat.le_of_mul_le_mul_left ?_ hk)
  calc
    _ ≤ (20 * (v.length-1)) * n.size^2 := Nat.mul_le_mul_right _ (by omega)
    _ = (v.length-1) * (20*n.size^2) := by ring
    _ ≤ (v.length-1) * (K*Mont.action K N) := Nat.mul_le_mul_left _ (Mont.action_lower hn hR)
    _ = K * ((v.length-1)*Mont.action K N) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ pay

/-- 每次全宽写出和再读入各一遍也不可能在时限内完成。 -/
theorem PaidPower.roundtrip (h : PaidPower n a xs) (chain : Built n a xs v)
    (hb : 65 ≤ n.size) (hc : C ≤ n.size) (pay : 2*(v.length-1)*n.size ≤ t) :
    CM.V n.size + C < t ∧ CM.U n.size + C < t := by
  have len := (h.steps chain).1
  apply square_slack hb hc
  rw [sq]
  exact (Nat.mul_le_mul_right _ (by omega : n.size ≤ 2*(v.length-1))).trans pay

/-- 阶超过四分之三位长时，仅写出一次全宽中间结果就足以超支。 -/
theorem PaidPower.write (h : PaidPower n a xs) (chain : Built n a xs v)
    (high : 2^((n.size+1)/2+n.size/4) < orderOf (a : ZMod n))
    (hb : 128 ≤ n.size) (hc : C ≤ n.size) (pay : (v.length-1)*n.size ≤ t) :
    CM.V n.size + C < t ∧ CM.U n.size + C < t := by
  have len := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (high.trans_le (h.steps chain).2)
  have work := Nat.mul_le_mul_right n.size (by omega : 3*n.size ≤ 4*(v.length-1))
  have big := Nat.mul_le_mul_right n.size hb
  have fast : CM.U n.size + C < t := by
    nlinarith only [CM.U_upper n.size,work,big,hc,pay, hb]
  exact ⟨lt_of_le_of_lt (Nat.add_le_add_right (CM.V_le_U _) _) fast,fast⟩

variable {S : Type} {B : Backend S} {M : Machines} {p : ℕ} {z : Bits}

theorem rejected_extension (h : Handoff.Replays M B.tree)
    (hz : z.length = WordScan.width p.size) (slow : CM.V p.size + C < B.work p z) :
    (M.ans p (z ++ [false])).1 = false ∧ (z ++ [false]).length ≤ budget p.size ∧
      CM.V p.size + C < M.v p (z ++ [false]) := by
  obtain ⟨bad,time,bound⟩ := B.probe p z hz
  refine ⟨(h _ _).1.trans bad,bound,?_⟩
  rw [(h _ _).2,time]
  omega

theorem no_E2 (h : Handoff.Replays M B.tree)
    (paid : ∀ i : ℕ, ∃ p : ℕ, p.Prime ∧ i ≤ p.size ∧
      ∃ z : Bits, z.length = WordScan.width p.size ∧ CM.V p.size + C < B.work p z) :
    ¬ Handoff.E2 M C := by
  rintro ⟨i,ok⟩
  obtain ⟨p,hp,hb,z,hz,slow⟩ := paid i
  obtain ⟨bad,bound,late⟩ := rejected_extension h hz slow
  exact late.not_ge (ok p hp hb _ bound bad)

end BitRace.ShortOrder.Prefix
