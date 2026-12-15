import BitRace.EF.Criterion.SingleOrder
import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Algorithm

/-! 从确定性检查和带因子表的短模数检查进入同一个逐行程序。
    只认证辅助模数与它的前驱，不要求给出主输入的前驱分解。 -/

namespace BitRace.EF.Criterion.Single

open UniformPair.Single LargeOrder

variable {n r b w : ℕ} {l : List ℕ}

def guard (n : ℕ) := UniformPair.scan (fun e => !UniformPair.rootTest n e) (n.size-1) 2

theorem guard_iff (hn : 2 ≤ n) : guard n = true ↔ UniformPair.NotPower n := by
  have hb : 2 ≤ n.size := Nat.lt_size.mpr hn
  rw [guard,UniformPair.scan_spec]
  constructor
  · intro h e he heq
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp he
    have hh := h e lo (by omega)
    simp [(UniformPair.rootTest_spec (by omega : 0 < e)).mpr heq] at hh
  · intro h e lo hi
    have hh := h e (Finset.mem_Icc.mpr ⟨lo,by omega⟩)
    have no := Bool.eq_false_iff.mpr (mt (UniformPair.rootTest_spec (by omega : 0 < e)).mp hh)
    simp [no]

def stream (n r m : ℕ) := UniformPair.scan (inspect n r) m 1

theorem stream_eq (n r m : ℕ) : stream n r m = scan n r m := by
  apply Bool.eq_iff_iff.mpr
  simp only [stream,UniformPair.scan_spec,scan,List.all_eq_true,List.mem_range]
  constructor
  · exact fun h i hi => h _ (by omega) (by omega)
  · intro h j hj hj'
    simpa only [Nat.sub_add_cancel hj] using h (j-1) (by omega)

def finish (n r : ℕ) :=
  (decide (2^20 ≤ n.size) || guard n) && stream n r (shifts n.size r)

theorem finish_iff (hn : 2 ≤ n) (hb : 8 ≤ n.size) (hr : 0 < r) (hrn : r < n)
    (h : Long n r (limit n.size)) (cop : r.Coprime n) :
    finish n r = true ↔ n.Prime := by
  rw [finish,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,guard_iff hn,stream_eq]
  by_cases hx : 2^20 ≤ n.size
  · simp only [hx,true_or,true_and,scan_only hn hx hr hrn h cop]
  · simp only [hx,false_or,reduced_iff hn hb hr hrn h cop]

def authenticate (r : ℕ) (l : List ℕ) :=
  UniformPair.algorithm r && decide (l.prod = r-1) && l.all UniformPair.algorithm

theorem authenticate_iff : authenticate r l = true ↔ r.Prime ∧ Certified r l := by
  simp only [authenticate,Bool.and_eq_true,UniformPair.algorithm_spec,List.all_eq_true,
    decide_eq_true_eq,Certified,and_assoc]

def factored (n r : ℕ) (l : List ℕ) :=
  decide (2 ≤ n ∧ 8 ≤ n.size ∧ 2 < r ∧ r < n) && authenticate r l &&
    permitted n r (limit n.size) l && finish n r

theorem factored_iff :
    factored n r l = true ↔
    2 ≤ n ∧ 8 ≤ n.size ∧ 2 < r ∧ r < n ∧ r.Prime ∧ Certified r l ∧
    r.Coprime n ∧ Long n r (limit n.size) ∧ n.Prime := by
  simp only [factored,Bool.and_eq_true,decide_eq_true_eq,authenticate_iff,and_assoc]
  constructor
  · rintro ⟨hn,hb,hr,hl,hp,hc,he,hf⟩
    obtain ⟨cop,long⟩ := (permit_iff hc hr hp).mp he
    exact ⟨hn,hb,hr,hl,hp,hc,cop,long,(finish_iff hn hb (by omega) hl long cop).mp hf⟩
  · rintro ⟨hn,hb,hr,hl,hp,hc,cop,long,hprime⟩
    exact ⟨hn,hb,hr,hl,hp,hc,(permit_iff hc hr hp).mpr ⟨cop,long⟩,
      (finish_iff hn hb (by omega) hl long cop).mpr hprime⟩

def width (b : ℕ) := (limit b).sqrt + 1

def pick (n : ℕ) :=
  let w := (width n.size)^2
  seek n (width n.size) (cap n.size w - (w+1)) (w+1)

def direct (n r : ℕ) :=
  decide (2 ≤ n ∧ 8 ≤ n.size ∧ 0 < r ∧ r < n ∧ r.Coprime n) &&
    shared n r (width n.size) && finish n r

def decidePrime (n : ℕ) :=
  if n.size < 65 then UniformPair.algorithm n else direct n (pick n)

theorem width_limit (b : ℕ) : limit b < (width b)^2 := by
  rw [width,sq]
  exact Nat.lt_succ_sqrt _

theorem direct_iff :
    direct n r = true ↔
    2 ≤ n ∧ 8 ≤ n.size ∧ 0 < r ∧ r < n ∧ r.Coprime n ∧
    Long n r ((width n.size)^2) ∧ n.Prime := by
  simp only [direct,Bool.and_eq_true,decide_eq_true_eq,shared_spec,and_assoc]
  have sub (h : Long n r ((width n.size)^2)) : Long n r (limit n.size) :=
    fun i hi => h i (hi.trans (width_limit _))
  constructor
  · rintro ⟨hn,hb,hr,hl,cop,h,hf⟩
    exact ⟨hn,hb,hr,hl,cop,h,(finish_iff hn hb hr hl (sub h) cop).mp hf⟩
  · rintro ⟨hn,hb,hr,hl,cop,h,hp⟩
    exact ⟨hn,hb,hr,hl,cop,h,(finish_iff hn hb hr hl (sub h) cop).mpr hp⟩

theorem cap_lt (hb : 65 ≤ b) : cap b ((width b)^2) < 2^(b-1) := by
  have bound (i : ℕ) (hi : 65 ≤ i) : 2*i^5 + 6 < 2^(i-1) := by
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      have h₁ := Nat.pow_le_pow_left (by omega : 8*(i+1) ≤ 9*i) 5
      rw [mul_pow,mul_pow] at h₁
      rw [show i.succ-1 = i-1+1 by omega,pow_succ 2]
      nlinarith only [ih,h₁,Nat.zero_le (i^5)]
  have hw : width b ≤ b := by
    rw [width,← Nat.lt_iff_add_one_le,Nat.sqrt_lt,limit]
    have : (b+10)^2 < 12*(b*b) := by nlinarith
    omega
  have hl := Nat.pow_le_pow_left hw 2
  have hh : (width b)^2+1 ≤ 2*b^2 := by nlinarith
  have hc := Nat.mul_le_mul (Nat.mul_le_mul_left b hl) hh
  unfold cap
  apply lt_of_le_of_lt _ (bound b hb)
  nlinarith only [hc]

theorem picked (hp : n.Prime) (hb : 65 ≤ n.size) :
    0 < pick n ∧ pick n < n ∧ (pick n).Coprime n ∧
    Long n (pick n) ((width n.size)^2) := by
  let w := (width n.size)^2
  have capSmall : cap n.size w < n :=
    (cap_lt hb).trans_le (Nat.lt_size.mp (by omega))
  have hw : w+1 ≤ cap n.size w := by
    unfold cap
    have h₁ := Nat.le_mul_of_pos_left (w+1) (by omega : 0 < n.size)
    by_cases hz : w = 0
    · simp [hz]
    nlinarith
  obtain ⟨low,high,alt,minimal⟩ := seek_spec n (width n.size) (cap n.size w-(w+1)) (w+1)
  have hi : pick n ≤ cap n.size w := high.trans (by omega)
  have cop (r : ℕ) (h : 0 < r) (hs : r ≤ cap n.size w) : r.Coprime n :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h (hs.trans_lt capSmall))).symm
  have lo : 0 < pick n := (Nat.succ_pos w).trans_le low
  refine ⟨lo,hi.trans_lt capSmall,cop _ lo hi,?_⟩
  rcases alt with eq|ok
  · obtain ⟨r,pos,le,h⟩ := exists_long hp.two_le w
    have hl : w+1 ≤ r := long_size pos h (cop _ pos le)
    have he : pick n = r := le_antisymm (minimal _ hl h) (by
      change r ≤ seek n (width n.size) (cap n.size w-(w+1)) (w+1)
      omega)
    rw [he]
    exact h
  · exact ok

/-- 一个全定义的逐字布尔版本。给出算法正确性，不附带双栈速度结论。 -/
theorem decidePrime_iff (n : ℕ) : decidePrime n = true ↔ n.Prime := by
  unfold decidePrime
  split
  · exact UniformPair.algorithm_spec _
  next hb =>
    rw [direct_iff]
    refine ⟨fun h => h.2.2.2.2.2.2,fun hp => ?_⟩
    obtain ⟨hl,hu,hc,hd⟩ := picked hp (by omega)
    exact ⟨hp.two_le,by omega,hl,hu,hc,hd,hp⟩

end BitRace.EF.Criterion.Single
