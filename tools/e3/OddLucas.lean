import tools.e3.LucasPath
import BitRace.Replay.Composite.GapPlan

/-! 奇间距对照。先构造同一输入的漏筛与主幂，再对首素因子收费。 -/
namespace BitRace.Replay.Composite.Thirty

open BitRace.EF.Criterion BitRace.ShortOrder BitRace.WordScan Spaced

variable {k p n q : ℕ}

/-- 当项数大于间距时，交换两个幂指数便得到两个足够小的因子。 -/
theorem swapped (hk : 3 ≤ k) (hp : k < p) : ¬ (rep (2^k) p).Prime := by
  let n := rep (2^k) p
  let y := 2^p
  have hx : 1 < 2^k := one_lt_pow₀ (by decide) (by omega)
  have hy : 1 < y := one_lt_pow₀ (by decide) (by omega)
  have hn : 2^(k*(p-1)) ≤ n := by
    rw [pow_mul]
    exact (bounds hx (by omega : 1 ≤ p)).1
  have a : y-1 < n := by
    have hl : p ≤ k*(p-1) := by
      have := Nat.mul_le_mul_right (p-1) hk
      omega
    have : y ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans hn
    omega
  have b : rep y k < n := by
    refine (bounds hy (by omega : 1 ≤ k)).2.trans_le (le_trans ?_ hn)
    unfold y
    rw [← pow_mul,← pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,mul_comm p]
    have := Nat.le_mul_of_pos_right p (show 0 < k by omega)
    rw [mul_comm p] at this
    omega
  have hd : n ∣ (y-1)*rep y k := by
    have he : (y-1)*rep y k+1 = (2^k-1)*n+1 := by
      rw [geom hy,show n = rep (2^k) p by rfl,geom hx]
      unfold y
      rw [← pow_mul,← pow_mul,mul_comm]
    rw [Nat.add_right_cancel he]
    exact dvd_mul_left _ _
  intro h
  have hpos : 0 < rep y k := lt_of_lt_of_le (by positivity) (bounds hy (by omega : 1 ≤ k)).1
  rcases h.dvd_mul.mp hd with h'|h'
  · exact a.not_ge (Nat.le_of_dvd (by omega) h')
  · exact b.not_ge (Nat.le_of_dvd hpos h')

theorem odd_miss (hk : Odd k) (hf : Dyadic.factor n = 2^k) : ¬ GapCheck.stop n := by
  rintro ⟨_,⟨i,he,_,hi⟩,_⟩
  rw [hf,zero_add] at hi
  have := (Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))) hi
  have := Nat.odd_iff.mp hk
  have := he.mpr rfl
  omega

theorem odd_index (hk : 15 ≤ k) (hp : 16 ≤ p) (ho : 30 ∣ p-1)
    (hq : q.Prime) (h : q ∣ rep (2^k) p - 1)
    {v : List ℕ} {i : ℕ} (hv : Chain v) (hi : v[i]? = some ((rep (2^k) p-1)/q)) :
    11*((rep (2^k) p).size-1) ≤ 15*i := by
  obtain ⟨d,he⟩ := dvd_mul_of_dvd_right ho k
  have hh := Nat.mul_le_mul hk (show 15 ≤ p-1 by omega)
  exact index_general (by omega) (by omega) (by omega : 3 ≤ d) (he.trans (mul_comm _ _)) hq h hv hi

/-- 把三十次分解的约束放到项数上，位间距不需要含任何指定的奇素因子。 -/
theorem choose_thirty {x s : ℕ} (hx : 1 < x) (hs : 0 < s) (h : x.Coprime s) (b : ℕ) :
    ∃ p, p.Prime ∧ b < p ∧ s ∣ rep x p-1 ∧ 30 ∣ p-1 := by
  have hc : x.Coprime ((x-1)*s) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_self_sub_right (by omega)).mpr (by simp),h⟩
  have ht : 0 < ((x-1)*s).totient := Nat.totient_pos.mpr (Nat.mul_pos (by omega) hs)
  obtain ⟨p,hp,hb,hr⟩ := Nat.exists_prime_gt_modEq_one b
    (show ((x-1)*s).totient*30 ≠ 0 by positivity)
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hr.symm
  refine ⟨p,hp,hb,cancel hx hp.one_lt.le ?_,?_⟩
  · rw [show p = ((x-1)*s).totient*30*d+1 by omega,pow_succ,pow_mul,pow_mul]
    simpa using (((Nat.ModEq.pow_totient hc).pow 30).pow d).mul_right x
  · rw [hd]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem odd_family (m b k : ℕ) [NeZero m] (hk : 15 ≤ k) (hod : Odd k) :
    ∃ p n : ℕ, b+300 < p ∧ p < n.size ∧ 30 ∣ p-1 ∧ n = rep (2^k) p ∧
      n%2 = 1 ∧ ¬ n.Prime ∧ Dyadic.blocked (guard m) n = false ∧
      Dyadic.factor n = 2^k ∧ Dyadic.hit n = false ∧ ¬ GapCheck.stop n ∧
      (∀ K, Dyadic.work K n = negative K n.size) ∧
      let a := OrderSample.base (Request.sample n)
      1 < a ∧ a < n ∧ a^(n-1)%n = 1 ∧ orderOf (a : ZMod n)^3 ≤ n := by
  obtain ⟨t,l,hl,hm⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne m)
  let x := 2^k
  have hx : 1 < x := one_lt_pow₀ (by decide) (by omega)
  have hc := Nat.coprime_two_left.mpr (hod.mul hl)
  obtain ⟨p,hp,hb,hd,h30⟩ := choose_thirty hx (by have := Nat.odd_iff.mp (hod.mul hl); omega : 0 < k*l)
    (hc.pow_left k) (b+300+x)
  let n := rep x p
  have hn : n = x*(x*rep x (p-2)+1)+1 := by
    unfold n
    conv => lhs; arg 2; rw [show p = p-2+1+1 by omega]
    rw [rep,rep]
  have hy : 0 < rep x (p-2) :=
    lt_of_lt_of_le (by positivity) (bounds hx (by omega : 1 ≤ p-2)).1
  have h₈ : 8 ∣ n-1 := by
    rw [hn,Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 3 ≤ k by omega)) _
  have hco : n.Coprime m := by
    rw [hm,Nat.coprime_mul_iff_right]
    exact ⟨(Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right t,
      Nat.Coprime.of_dvd_right ((dvd_mul_left l k).trans hd)
        ((Nat.coprime_self_sub_right (show 1 ≤ n by omega)).mpr (by simp))⟩
  have hkl : k < p := Nat.lt_two_pow_self.trans (show 2^k < p by omega)
  have hkp : k*p ∣ n-1 := by
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hkl)).symm
      |>.mul_dvd_of_dvd_of_dvd ((dvd_mul_right k l).trans hd) (prime_dvd hx hp (by omega))
  obtain ⟨ho,hw,hf,hh,ht⟩ := misses (by omega : 3 ≤ k) hy hco hn
  have hi : p < n.size := by
    rw [show n = rep (2^k) p by rfl,size_eq (by omega) (by omega)]
    have := Nat.mul_le_mul_right (p-1) hk
    omega
  refine ⟨p,n,by omega,hi,h30,rfl,ho,
    swapped (by omega) hkl,hw,hf,hh,odd_miss hod hf,ht,?_⟩
  dsimp only [Request.sample]
  rw [Request.zeros]
  let w := WordScan.width n.size
  let a := 2^w
  have ha : 1 < a := one_lt_pow₀ (by decide) (WordScan.width_pos _).ne'
  have hv : a < n := (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show w < n.size-1 by unfold w WordScan.width; omega)).trans_le (Nat.lt_size.mp (by omega))
  have he : orderOf (2 : ZMod n) = k*p := exact_order (by omega) (by omega)
  have hc' : (a : ZMod n) = (2 : ZMod n)^w := by unfold a; push_cast; rfl
  have hu : orderOf (a : ZMod n) ∣ k*p := by
    apply orderOf_dvd_of_pow_eq_one
    rw [hc',← pow_mul,mul_comm,pow_mul,← he,pow_orderOf_eq_one,one_pow]
  refine ⟨ha,hv,?_,?_⟩
  · have hr := power_one_iff.mp (orderOf_dvd_iff_pow_eq_one.mp (hu.trans hkp))
    rwa [Nat.ModEq,Nat.mod_eq_of_lt (show 1 < n by omega)] at hr
  · have h₁ : orderOf (a : ZMod n) ≤ (2*p)^2 :=
      (Nat.le_of_dvd (Nat.mul_pos (by omega) hp.pos) hu).trans (by nlinarith)
    have h₂ : 2^(2*p) ≤ n := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 2*p ≤ k*(p-1) by have := Nat.mul_le_mul_right (p-1) hk; omega)).trans ?_
      rw [pow_mul]
      exact (bounds hx (by omega : 1 ≤ p)).1
    refine (Nat.pow_le_pow_left h₁ 3).trans (le_trans ?_ h₂)
    rw [← pow_mul,mul_comm 2 3,pow_mul,mul_comm 2 p,pow_mul,mul_comm p 2]
    exact Nat.pow_le_pow_left (Alternating.order_bound (by omega)) _

/-- 同一个全零字的主幂通过，原流程不进入 gcd。若真的为首商逐次写回，
    即使跳过部分写入，也可直接用该字本身作超时拒绝证书。 -/
theorem exposed {S : Type} (B : Backend S) (m b k C : ℕ) [NeZero m]
    (hk : 15 ≤ k) (hod : Odd k) :
    ∃ n : ℕ, b < n.size ∧ n%2 = 1 ∧ ¬ n.Prime ∧
      Dyadic.blocked (guard m) n = false ∧ Dyadic.hit n = false ∧ ¬ GapCheck.stop n ∧
      let z := Request.sample n
      let a := OrderSample.base z
      z.length = WordScan.width n.size ∧ z.length ≤ budget n.size ∧ a^(n-1)%n = 1 ∧
      (∀ (auth : ℕ → Bool) (l : List ℕ), (∀ q, auth q = true → Nat.Prime q) →
        (Prefix.test auth n a l).gcd = none ∧ Prefix.Zero.check auth n a l = false) ∧
      (∀ q : ℕ, q.Prime → q ∣ n-1 → ∀ (v : List ℕ) (i : ℕ),
        Chain v → v[i]? = some ((n-1)/q) → 11*(n.size-1) ≤ 15*i) ∧
      (Writes B n z → ¬ B.Deadline n C ∧ CM.V n.size+C < (B.tree n).time z+1 ∧
        (∀ auth, (∀ q, auth q = true → Nat.Prime q) → Prefix.Implements B auth n →
          (B.tree n).accept z = false)) := by
  obtain ⟨p,n,hl,hi,h30,he,ho,hn,hb,_,hh,miss,_,ha,hx,hy,hu⟩ := odd_family m (b+C) k hk hod
  have hz : (Request.sample n).length = WordScan.width n.size := List.length_replicate ..
  refine ⟨n,by omega,ho,hn,hb,hh,miss,hz,hz.trans_le (by have := width_budget n.size; omega),
    hy,?_,?_,?_⟩
  · intro auth l safe
    have hd : orderOf (OrderSample.base (Request.sample n) : ZMod n) ∣ n-1 := by
      apply orderOf_dvd_of_pow_eq_one
      apply power_one_iff.mpr
      rwa [Nat.ModEq,Nat.mod_eq_of_lt (show 1 < n by omega)]
    have hp := Nat.pos_of_dvd_of_pos hd (by omega)
    rw [Prefix.Zero.check_eq safe]
    exact ⟨Request.low_test (by omega) safe hy
      ((Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)).trans hu),
      Bool.eq_false_iff.mpr fun h => hn (Prefix.sound safe h)⟩
  · subst n
    exact fun _ hq h _ _ hv hidx => odd_index hk (by omega) h30 hq h hv hidx
  · rintro ⟨q,v,i,hq,hd,hv,hidx,pay⟩
    have hlen : 11*(n.size-1) ≤ 15*i := by
      subst n
      exact odd_index hk (by omega) h30 hq hd hv hidx
    have h := cost (by omega) (by omega : C ≤ n.size) hlen pay
    have time := (B.clocks n _ hz).1
    refine ⟨fun d => ?_,by omega,fun auth safe spec => ?_⟩
    · have := d _ hz
      omega
    · exact (B.spec n _ hz).2.trans ((Request.on_composites B hn safe).mp spec _ hz)

end BitRace.Replay.Composite.Thirty
