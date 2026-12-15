import tools.e3.Thirty
import tools.e3.ReachPrefix
import tools.e3.Zero

/-! 共享链的首个目标及同一预算内叶的条件超时。 -/
namespace BitRace.Replay.Composite.Thirty

open BitRace.ShortOrder BitRace.WordScan Spaced

variable {t p n q : ℕ} {auth : ℕ → Bool} {l : List ℕ} {S : Type}

theorem head (hb : 5 ≤ n.size) (h : Prefix.Covers n auth l) :
    ∃ q r, l = q::r ∧ Nat.Prime q ∧ q ∣ n-1 := by
  obtain ⟨u,⟨he,hq⟩,hu,_⟩ := h
  cases l with
  | nil =>
    simp only [List.prod_nil,mul_one] at he
    have ht := Nat.lt_size.mp (show n.size/256+1 < n.size by omega)
    rw [pow_succ] at ht
    have hl : 4 ≤ n := Nat.lt_size.mp (show 2 < n.size by omega)
    omega
  | cons q l =>
    refine ⟨q,l,rfl,hq q (by simp),?_⟩
    rw [he,Nat.add_sub_cancel,List.prod_cons]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- 对每一个短字和每一份合格排序，即便仅重放到第一项也已足够。 -/
theorem covered (ht : 0 < t) (hp : 3 ≤ p) (hn : n = number t p)
    (hb : 300 ≤ n.size) (z : Bits) (hz : z.length = width n.size)
    (h : Prefix.Covers n auth l) :
    ∃ j rest, (Prefix.test auth n (OrderSample.base z) l).powers = j::rest ∧
      ∀ (v : List ℕ) (i : ℕ), Chain v → v[i]? = some j → 11*(n.size-1) ≤ 15*i := by
  obtain ⟨q,r,rfl,hq,hd⟩ := head (by omega) h
  obtain ⟨pos,lt⟩ := OrderSample.base_small (p := n) (by omega) (z := z)
    (hz.trans_le (WordScan.width_small (by omega)))
  obtain ⟨rest,eq⟩ := Request.first (by omega) pos lt hq.two_le hd auth r
  subst n
  exact ⟨_,rest,eq,fun _ _ hv hi => index_bound ht hp hq hd hv hi⟩

/-- 只要求存在一个字实际按此方式花钱。允许自由选择字和首素因子。 -/
def Writes (B : Backend S) (n : ℕ) (z : Bits) : Prop :=
  ∃ (q : ℕ) (v : List ℕ) (i : ℕ), q.Prime ∧ q ∣ n-1 ∧ Chain v ∧
    v[i]? = some ((n-1)/q) ∧ n.size * (i-n.size/30) ≤ B.work n z

theorem slow (B : Backend S) (ht : 0 < t) (hp : 3 ≤ p) (hn : n = number t p)
    (hb : 300 ≤ n.size) {C : ℕ} (hc : C ≤ n.size) {z : Bits}
    (hz : z.length = width n.size) (hw : Writes B n z) :
    ¬ B.Deadline n C ∧ (z ++ [false]).length ≤ budget n.size ∧
      (B.tree n).accept (z ++ [false]) = false ∧
      CM.V n.size+C < (B.tree n).time (z ++ [false])+1 := by
  obtain ⟨q,v,i,hq,hd,hv,hi,pay⟩ := hw
  subst n
  have h := cost hb hc (index_bound ht hp hq hd hv hi) pay
  obtain ⟨bad,time,len⟩ := B.probe _ _ hz
  refine ⟨fun bound => ?_,len,bad,by omega⟩
  have := bound _ hz
  omega

theorem family (m b t : ℕ) [NeZero m] (ht : Odd t) :
    ∃ p n : ℕ, b+300 < p ∧ p < n.size ∧ n = number t p ∧
      n%2 = 1 ∧ ¬ n.Prime ∧ Dyadic.blocked (guard m) n = false ∧
      Dyadic.factor n = 2^(120*t) ∧ Dyadic.hit n = false ∧
      (∀ K, Dyadic.work K n = negative K n.size) ∧
      let a := OrderSample.base (Request.sample n)
      1 < a ∧ a < n ∧ a^(n-1)%n = 1 ∧
        ∀ (auth : ℕ → Bool) (l : List ℕ), (∀ q, auth q = true → Nat.Prime q) →
          (Prefix.test auth n a l).gcd = none ∧ Prefix.Zero.check auth n a l = false := by
  obtain ⟨p,n,hl,hi,he,ho,hn,hb,hf,hh,hk,ha,hx,hy,hr,hu⟩ :=
    Spaced.family m (15*t) (b+300) ((by decide : Odd 15).mul ht)
  rw [show 8*(15*t) = 120*t by ring] at he hf
  refine ⟨p,n,hl,hi,he,ho,hn,hb,hf,hh,hk,?_⟩
  dsimp only [Request.sample]
  rw [Request.zeros]
  refine ⟨ha,hx,hy,fun auth l safe => ⟨Request.low_test (by omega) safe hy ?_,?_⟩⟩
  · exact (Nat.pow_le_pow_right (by exact (show 0 < p by omega).trans_le hr)
      (by decide : 2 ≤ 3)).trans hu
  · rw [Prefix.Zero.check_eq safe]
    exact Bool.eq_false_iff.mpr fun h => hn (Prefix.sound safe h)

/-- 前筛未拦截且继续按全宽共享链求首个商时，任意固定加性豁免都不够。 -/
theorem barrier (B : Backend S) (m b t C : ℕ) [NeZero m] (ht : Odd t)
    (paid : ∀ p n : ℕ, b < p → p < n.size → n = number t p →
      n%2 = 1 → ¬ n.Prime → Dyadic.blocked (guard m) n = false → Dyadic.hit n = false →
        ∃ z : Bits, z.length = width n.size ∧ Writes B n z) :
    ∃ n : ℕ, b < n.size ∧ n%2 = 1 ∧ ¬ n.Prime ∧ ¬ B.Deadline n C ∧
      ∃ w : Bits, w.length ≤ budget n.size ∧ (B.tree n).accept w = false ∧
        CM.V n.size+C < (B.tree n).time w+1 := by
  obtain ⟨p,n,hl,hi,he,ho,hn,hb,_,hh,_⟩ := family m (b+C) t ht
  obtain ⟨z,hz,hw⟩ := paid p n (by omega) hi he ho hn hb hh
  have := Nat.odd_iff.mp ht
  obtain ⟨d,h⟩ := slow B (by omega) (by omega) he (by omega) (by omega : C ≤ n.size) hz hw
  exact ⟨n,by omega,ho,hn,d,z++[false],h⟩

end BitRace.Replay.Composite.Thirty
