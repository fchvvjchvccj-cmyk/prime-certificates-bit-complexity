import BitRace.Replay.Composite.CountPlan
import tools.e3.WordGate

/-! 非零短字族。八次幂同余来自同一个输入，轮筛模数可以任意预先固定。 -/
namespace BitRace.Replay.Composite.Octave

open BitRace.EF.Criterion BitRace.ShortOrder

variable {s x n m : ℕ}

structure Sample (s x n m : ℕ) : Prop where
  large : 400 ≤ s
  lower : 15*2^s < 16*x
  upper : x < 2^s
  eq : x^8 = 15*n+1
  wheel : n.Coprime m
  low : n%256 = 17
  mod103 : n%103 = 48

private theorem residues {a : ℕ} (eq : a = 15*n+1) (h : 256 ∣ a) (k : 103 ∣ a) :
    n%256 = 17 ∧ n%103 = 48 := by
  have h1 : 256 ∣ n+239 := by
    have : 239*a = (n+239)+256*(14*n) := by rw [eq]; ring
    exact (Nat.dvd_add_left (dvd_mul_right 256 (14*n))).mp
      (this ▸ h.trans (dvd_mul_left a 239) : 256 ∣ (n+239)+256*(14*n))
  have h2 : 103 ∣ n+55 := by
    have : 55*a = (n+55)+103*(8*n) := by rw [eq]; ring
    exact (Nat.dvd_add_left (dvd_mul_right 103 (8*n))).mp
      (this ▸ k.trans (dvd_mul_left a 55) : 103 ∣ (n+55)+103*(8*n))
  omega

private theorem cop (hz : n%15 = 8) : ¬ 3 ∣ n ∧ ¬ 5 ∣ n := by omega

set_option maxHeartbeats 600000 in
theorem family (m b : ℕ) [NeZero m] : ∃ s x n, b < s ∧ Sample s x n m := by
  obtain ⟨e,l,hl,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne m) 3 (by decide)
  have ht : l ≠ 0 := by rintro rfl; simp at he; exact NeZero.ne m he
  obtain ⟨f,u,hu,hf⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht 5 (by decide)
  have h₃ := Nat.Coprime.of_dvd_right (show u ∣ l by rw [hf]; exact dvd_mul_left _ _)
    (Nat.prime_three.coprime_iff_not_dvd.mpr hl)
  have p₅ : Nat.Prime 5 := by decide
  have h₅ := p₅.coprime_iff_not_dvd.mpr hu
  have h : Nat.Coprime 15 u := by
    change Nat.Coprime (3*5) u
    exact Nat.coprime_mul_iff_left.mpr ⟨h₃,h₅⟩
  let L := 206*u
  have hc : Nat.Coprime 225 L := Nat.coprime_mul_iff_right.mpr ⟨by decide,h.pow_left 2⟩
  obtain ⟨r,hr,hr'⟩ := Nat.chineseRemainder hc 16 0
  let M := 225*L
  have hp : 0 < u := by by_contra! h0; simp [show u = 0 by omega] at hf; contradiction
  have hM : 0 < M := by unfold M L; positivity
  let s := 16*(r+M+1)+b+400
  have hs : s < 2^s := Nat.lt_two_pow_self
  let t := 15*2^s/16/M+1
  let x := r+M*t
  have bounds : 15*2^s < 16*x ∧ x < 2^s := by
    have := Nat.div_add_mod (15*2^s/16) M
    have := Nat.mod_lt (15*2^s/16) hM
    unfold x t
    rw [mul_add M,mul_one]
    unfold s at *
    omega
  have hd : x ≡ 16 [MOD 225] := by
    have hm : M*t ≡ 0 [MOD 225] := Nat.modEq_zero_iff_dvd.mpr
      ((dvd_mul_right _ L).trans (dvd_mul_right _ _))
    simpa [x] using hr.add hm
  have hx : L ∣ x := by
    apply Nat.modEq_zero_iff_dvd.mp
    have hm : M*t ≡ 0 [MOD L] := Nat.modEq_zero_iff_dvd.mpr
      ((dvd_mul_left _ 225).trans (dvd_mul_right _ _))
    exact hr'.add hm
  have h2 := pow_dvd_pow_of_dvd (show 2 ∣ x from dvd_trans (by unfold L; omega) hx) 8
  have h103 : 103 ∣ x^8 := dvd_trans (dvd_trans (by unfold L; omega) hx) (dvd_pow_self _ (by decide))
  have h8 := hd.pow 8
  rw [Nat.ModEq] at h8
  norm_num at h8 h2
  let v := x^8/225
  have hdv : x^8 = 225*v+121 := by
    have heq := Nat.div_add_mod (x^8) 225
    rw [h8] at heq
    exact heq.symm
  let n := 15*v+8
  have eq : x^8 = 15*n+1 := by rw [hdv]; unfold n; ring
  have hz : n%15 = 8 := by unfold n; simp
  refine ⟨s,x,n,by unfold s; omega,by
    constructor
    · unfold s; omega
    · exact bounds.1
    · exact bounds.2
    · exact eq
    · rw [he,hf,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
      refine ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr (cop hz).1).symm.pow_right e,
        (p₅.coprime_iff_not_dvd.mpr (cop hz).2).symm.pow_right f,?_⟩
      have hv : u ∣ x^8 := ((dvd_mul_left _ 206).trans hx).trans (dvd_pow_self _ (by decide))
      apply Nat.Coprime.of_dvd_right hv
      rw [eq]
      simp
    · exact (residues eq h2 h103).1
    · exact (residues eq h2 h103).2⟩

theorem high (h : Sample s x n m) :
    2^(8*s-1) < x^8 ∧ x^8 < 2^(8*s) := by
  have hs := h.large
  have a := Nat.pow_lt_pow_left h.lower (by decide : (8:ℕ) ≠ 0)
  rw [mul_pow,mul_pow,← pow_mul,mul_comm s] at a
  norm_num at a
  have e : 2^(8*s) = 2^(8*s-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  refine ⟨by omega,?_⟩
  rw [mul_comm 8,pow_mul]
  exact Nat.pow_lt_pow_left h.upper (by decide)

theorem sizes (h : Sample s x n m) :
    8*s-4 ≤ n.size ∧ n.size ≤ 8*s-3 ∧ 2^(8*s-5) ≤ n-1 ∧ 300 ≤ n.size ∧ 256 < n := by
  have hs := h.large
  obtain ⟨a,b⟩ := high h
  have he := h.eq
  have e : 2^(8*s-1) = 2^(8*s-5)*16 := by
    rw [show 8*s-1 = 8*s-5+4 by omega,pow_add]; rfl
  have e' : 2^(8*s) = 2^(8*s-3)*8 := by
    rw [show 8*s = 8*s-3+3 by omega,pow_add]; rfl
  have hl : 256 < 2^(8*s-5) := by have := Nat.lt_two_pow_self (n := 8*s-5); omega
  have ha := Nat.lt_size.mpr (by omega : 2^(8*s-5) ≤ n)
  have hb := Nat.size_le.mpr (by omega : n < 2^(8*s-3))
  omega

theorem interval (h : Sample s x n m) :
    let w := WordScan.width n.size
    w = 3*s-1 ∧ 2^w < x^3 ∧ x^3 < 2^(w+1) ∧ x^3 < n := by
  obtain ⟨hl,hu,_,_,_⟩ := sizes h
  have hs := h.large
  have a := Nat.pow_lt_pow_left h.lower (by decide : (3:ℕ) ≠ 0)
  rw [mul_pow,mul_pow,← pow_mul,mul_comm s] at a
  norm_num at a
  have e : 2^(3*s) = 2^(3*s-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hr : x^3 < 2^(3*s) := by
    rw [mul_comm 3,pow_mul]
    exact Nat.pow_lt_pow_left h.upper (by decide)
  have hw : WordScan.width n.size = 3*s-1 := by unfold WordScan.width; omega
  have hu' : x^3 < 2^(WordScan.width n.size+1) := by rwa [hw,Nat.sub_add_cancel (by omega)]
  exact ⟨hw,by rw [hw]; omega,hu',hr.trans_le (Nat.lt_size.mp (by omega))⟩

theorem encode {a w : ℕ} (hl : 2^w ≤ a) (hu : a < 2^(w+1)) :
    ∃ z : Bits, z.length = w ∧ OrderSample.base z = a := by
  induction w generalizing a with
  | zero =>
    have : a = 1 := by norm_num at hl hu; omega
    exact ⟨[],rfl,this.symm⟩
  | succ w ih =>
    rw [pow_succ] at hl hu
    obtain ⟨z,hz,ha⟩ := ih (a := a/2) (by omega) (by omega)
    refine ⟨decide (a%2 = 1)::z,by simp [hz],?_⟩
    unfold OrderSample.base
    rw [StackSaving.prepend]
    change Nat.bit _ (OrderSample.base z) = a
    rw [ha]
    by_cases he : a%2 = 1 <;> simp [he,Nat.bit] <;> omega

theorem word (h : Sample s x n m) :
    ∃ z : Bits, z.length = WordScan.width n.size ∧ OrderSample.base z = x^3 ∧
      z ≠ List.replicate z.length false := by
  obtain ⟨_,hl,hu,_⟩ := interval h
  obtain ⟨z,hz,ha⟩ := encode hl.le hu
  refine ⟨z,hz,ha,fun eq => ?_⟩
  have he := congrArg OrderSample.base eq
  rw [ha,Request.zeros,hz] at he
  omega

theorem no_top (h : Sample s x n m) (j : ℕ) : n ≠ (n-1)/16 + 2^j := by
  have hn := h.low
  have he := h.eq
  obtain ⟨hl,hu⟩ := high h
  intro ht
  have e : x^8 = 2^(4+j) := by rw [pow_add]; norm_num; omega
  rw [e] at hl hu
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hl
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hu
  omega

theorem missed [NeZero m] (h : Sample s x n m) :
    n%2 = 1 ∧ Dyadic.blocked (Spaced.guard m) n = false ∧ Dyadic.factor n = 16 ∧
    Dyadic.hit n = false ∧ ¬ GapCheck.stop n ∧ ¬ CountGap.stop n ∧
    WordGate.matchTop n (CountGap.quot n) = false ∧
    ∀ K, Dyadic.work K n = Spaced.negative K n.size ∧ CountGap.bill K n = GapCheck.fee K n := by
  have hl := h.low
  have hn := (sizes h).2.2.2.2
  obtain ⟨ho,hw,hf,hd,hk⟩ := Spaced.misses (k := 4) (by decide)
    (show 0 < n/256 by omega) h.wheel (by norm_num; omega)
  have hq : CountGap.quot n = (n-1)/16 := by rw [CountGap.quot,hf]; rfl
  have ht : ¬ CountGap.top n (CountGap.quot n) := by
    rw [hq]
    rintro ⟨j,_,hj⟩
    exact no_top h j hj
  refine ⟨ho,hw,hf,hd,?_,fun v => ht v.1,?_,fun K => ⟨hk K,?_⟩⟩
  · intro v
    obtain ⟨j,_,_,hj⟩ := v.1
    rw [hf] at hj
    exact no_top h j hj
  · rw [WordGate.matchTop,hq]
    simp [no_top h]
  · simp [CountGap.bill,CountGap.passes,ht]

private theorem exclude (i : Fin 103) :
    let r := i.val^2%103
    r ≠ 48 ∧ r ≠ 10 ∧ r ≠ 87 ∧ r ≠ 22 := by
  revert i
  decide +kernel

open SquareTest in
theorem squared (h : Sample s x n m) :
    caught suite n = false ∧ yes (SquareTest.family 14) n = true := by
  have hn := (sizes h).2.2.2.2
  refine ⟨?_,criterion.mpr ⟨by change 17 < n; omega,x^4,?_⟩⟩
  · rw [Bool.eq_false_iff]
    intro hc
    obtain ⟨P,hp,hyes⟩ := List.any_eq_true.mp hc
    obtain ⟨t,ht⟩ := (criterion.mp hyes).2
    have no := exclude ⟨t%103,Nat.mod_lt _ (by decide)⟩
    dsimp only at no
    rw [← Nat.pow_mod,← ht] at no
    have hm := h.mod103
    simp [suite] at hp
    rcases hp with rfl|rfl|rfl|rfl <;>
      norm_num [target,square,SquareTest.family,Nat.add_mod,Nat.mul_mod,hm] at no
  · change 15*n+1 = (x^4)^2
    rw [← pow_mul]
    exact h.eq.symm

theorem powers (h : Sample s x n m) :
    (x^3)^8 ≡ 1 [MOD n] ∧ (x^3)^((n-1)/2)%n = 1 ∧
    (x^3)^(n-1)%n = 1 ∧ orderOf (↑(x^3 : ℕ) : ZMod n)^2 ≤ n := by
  have hn := (sizes h).2.2.2.2
  have hl := h.low
  have ht : x^8 ≡ 1 [MOD n] := by rw [h.eq]; simp [Nat.ModEq]
  have ha : (x^3)^8 ≡ 1 [MOD n] := by
    rw [← pow_mul,mul_comm,pow_mul]
    simpa using ht.pow 3
  have unit (j : ℕ) (hd : 8 ∣ j) : (x^3)^j%n = 1 := by
    obtain ⟨r,rfl⟩ := hd
    have he := ha.pow r
    rwa [one_pow,Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1 < n),← pow_mul] at he
  have hd := orderOf_dvd_of_pow_eq_one (power_one_iff.mpr ha)
  have le := Nat.le_of_dvd (by decide : 0 < 8) hd
  exact ⟨ha,unit _ (by omega),unit _ (by omega),
    (Nat.pow_le_pow_left le 2).trans (by omega)⟩

/-- 从奇商向上平方时，第四次幂是非平凡的 1 的平方根。 -/
theorem root (h : Sample s x n m) :
    (x^3)^((n-1)/4)%n = x^4 ∧ 1 < x^4 ∧ x^4 < n-1 := by
  have hn := (sizes h).2.2.2.2
  have hl := h.low
  have hs := h.large
  have hh : 16 < x := by
    have := Nat.lt_two_pow_self (n := s)
    have := h.lower
    omega
  have hv := Nat.pow_lt_pow_left hh (by decide : (4:ℕ) ≠ 0)
  have he : x^4*x^4 = 15*n+1 := by rw [← pow_add]; exact h.eq
  have ht : x^4 < n-1 := by
    have := Nat.mul_le_mul_right (x^4) (by omega : 16 ≤ x^4)
    omega
  refine ⟨?_,by omega,ht⟩
  have hr : (x^3)^((n-1)/4) ≡ x^4 [MOD n] := by
    rw [← pow_mul,show 3*((n-1)/4) = 8*((3*((n-1)/4))/8)+4 by omega,pow_add,pow_mul]
    have hy : x^8 ≡ 1 [MOD n] := by rw [h.eq]; simp [Nat.ModEq]
    simpa using (hy.pow (3*((n-1)/4)/8)).mul_right (x^4)
  rwa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : x^4 < n)] at hr

theorem decline (h : Sample s x n m) {auth : ℕ → Bool}
    (safe : ∀ q, auth q = true → Nat.Prime q) (l : List ℕ) :
    (Prefix.test auth n (x^3) l).gcd = none ∧ Prefix.Zero.check auth n (x^3) l = false := by
  obtain ⟨_,_,hu,hs⟩ := powers h
  exact ⟨Request.low_test (by have := (sizes h).2.2.2.2; omega) safe hu hs,
    (Prefix.Zero.check_eq safe).trans (WordGate.small safe hs)⟩

theorem drop (h : Sample s x n m) (auth : ℕ → Bool) (l : List ℕ) :
    Prefix.test auth n (x^3) (2::l) =
      Prefix.withPower ((n-1)/2) (Prefix.scan auth n (x^3) l ((n-1)/2) 1 1 true) := by
  obtain ⟨_,_,_,hb,hn⟩ := sizes h
  obtain ⟨_,hl,_,hu⟩ := interval h
  have h₁ : ¬ Prefix.Long n 1 := by unfold Prefix.Long; rw [Nat.size_one]; omega
  have h₂ : Prefix.Long n (n-1) := by
    unfold Prefix.Long
    have := Binary.pred_size (by omega : 1 < n)
    omega
  have hd : 2 ∣ n-1 := by have := h.low; omega
  rw [Prefix.test,ite_eq_left ⟨by omega,hu⟩,Prefix.scan,ite_eq_right h₁,ite_eq_left h₂]
  simp [hd,Binary.value,(powers h).2.1]

variable {q i : ℕ}

theorem cap (h : Sample s x n m) (hq : q.Prime) (hd : q ∣ n-1) : q < 2^(2*s+1) := by
  have hs := h.large
  have hh : 16 < x := by
    have := Nat.lt_two_pow_self (n := s)
    have := h.lower
    omega
  have hx : 2*x+2 < x^2 := by nlinarith
  have he := h.eq
  have hn := (sizes h).2.2.2.2
  have ha : 15*(n-1) = (x^2-2)*(x^2+2)*(x^2+2*x+2)*(x^2+2-2*x) := by
    rw [show 15*(n-1) = x^8-16 by omega]
    zify [show 16 ≤ x^8 by omega,show 2 ≤ x^2 by omega,show 2*x ≤ x^2+2 by omega]
    ring
  have hv := hd.trans (dvd_mul_left (n-1) 15)
  rw [ha,hq.dvd_mul,hq.dvd_mul,hq.dvd_mul] at hv
  have hb : 2*x^2 < 2^(2*s+1) := by
    rw [pow_succ' 2 (2*s),mul_comm 2 s,pow_mul]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h.upper (by decide)) (by decide)
  rcases hv with ((hd'|hd')|hd')|hd' <;>
    have := Nat.le_of_dvd (by omega) hd' <;> omega

theorem index (h : Sample s x n m) (hq : q.Prime) (hd : q ∣ n-1)
    {v : List ℕ} (hv : Chain v) (hi : v[i]? = some ((n-1)/q)) :
    6*s-5 ≤ i ∧ 11*(n.size-1) ≤ 15*i := by
  obtain ⟨_,hu,hl,_⟩ := sizes h
  have hs := h.large
  have he : 2^(8*s-5) < 2^(2*s+1+i) := by
    rw [pow_add]
    calc
      _ ≤ n-1 := hl
      _ = q*((n-1)/q) := (Nat.mul_div_cancel' hd).symm
      _ ≤ q*2^i := Nat.mul_le_mul_left _ (hv.exponent_le _ _ hi)
      _ < _ := Nat.mul_lt_mul_of_pos_right (cap h hq hd) (by positivity)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he
  omega

open BitRace.WordScan

theorem covered (h : Sample s x n m) {auth : ℕ → Bool} {l : List ℕ}
    (hc : Prefix.Covers n auth l) :
    ∃ j rest, (Prefix.test auth n (x^3) l).powers = j::rest ∧
      ∀ (v : List ℕ) (i : ℕ), Chain v → v[i]? = some j → 6*s-5 ≤ i := by
  have hb := (sizes h).2.2.2.1
  obtain ⟨q,r,rfl,hq,hd⟩ := Thirty.head (by omega) hc
  obtain ⟨_,hl,_,hu⟩ := interval h
  obtain ⟨t,ht⟩ := Request.first (by omega) (by omega) hu hq.two_le hd auth r
  exact ⟨_,t,ht,fun _ _ hv hi => (index h hq hd hv hi).1⟩

theorem slow {S : Type} (B : Backend S) (h : Sample s x n m)
    {C : ℕ} (hc : C ≤ n.size) {z : Bits} (hz : z.length = WordScan.width n.size)
    (hw : Thirty.Writes B n z) :
    ¬ B.Deadline n C ∧ (z++[false]).length ≤ budget n.size ∧
      (B.tree n).accept (z++[false]) = false ∧
      CM.V n.size + C < (B.tree n).time (z++[false])+1 := by
  obtain ⟨q,v,i,hq,hd,hv,hi,pay⟩ := hw
  have ht := Thirty.cost (sizes h).2.2.2.1 hc (index h hq hd hv hi).2 pay
  obtain ⟨bad,time,len⟩ := B.probe _ _ hz
  refine ⟨fun d => ?_,len,bad,by omega⟩
  have := d _ hz
  omega

theorem direct [NeZero m] {K k : ℕ} [NeZero K] {V : Type} [Fintype V]
    (B : CountGap.Tail K (Spaced.guard m) V)
    (e : Addr (CountGap.PC K _ V ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (h : Sample s x n m) (c : Bits) :
    ((CountGap.machine B).plan.machine e).v n c =
      Dyadic.setup K n + Spaced.negative K n.size + 2*GapCheck.fee K n + 2 +
        (B.tree n).time c := by
  obtain ⟨ho,hw,_,hd,hg,hc,_,ht⟩ := missed h
  rw [CountGap.clock B e ho hw hd hg,ite_eq_right hc,CountGap.front,(ht K).1,(ht K).2]
  omega

theorem barrier {S : Type} (B : Backend S) (m b : ℕ) [NeZero m] :
    ∃ s x n z, b < n.size ∧ Sample s x n m ∧ ¬ n.Prime ∧
      List.length z = WordScan.width n.size ∧ OrderSample.base z = x^3 ∧
      z ≠ List.replicate z.length false ∧
      (Thirty.Writes B n z → ∀ C ≤ n.size, ¬ B.Deadline n C ∧
        (z++[false]).length ≤ budget n.size ∧ (B.tree n).accept (z++[false]) = false ∧
          CM.V n.size+C < (B.tree n).time (z++[false])+1) := by
  obtain ⟨s,x,n,hs,h⟩ := family m b
  obtain ⟨z,hz,ha,hne⟩ := word h
  have := (sizes h).1
  exact ⟨s,x,n,z,by omega,h,SquareTest.sound (squared h).2,hz,ha,hne,
    fun hw _ hc => slow B h hc hz hw⟩

end BitRace.Replay.Composite.Octave
