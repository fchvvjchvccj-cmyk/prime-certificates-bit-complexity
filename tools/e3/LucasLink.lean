import tools.e3.LiftReuse
import LucasBarrier

/-! 对接主仓 R0023 的 LucasBarrier。只执行星形链到六分之一幂，
    需要回退时才续算立方。指数链与双栈运行时间分开。 -/
namespace BitRace.Replay.Composite.LucasLink

open LucasFusion LucasGap LucasBarrier Finset
open BitRace.ShortOrder BitRace.ShortOrder.Prefix BitRace.Marked.MontGuard

variable {V W : Finset ℕ} {m s r n a k t : ℕ}

theorem six (r m : ℕ) : candidate r (2*m+1)-1 = 6*(2^r*P m) := by
  rw [candidate,Nat.add_sub_cancel,half,LucasBarrier.factor]; ring

private theorem lastStar (h : Star V m s) : m ∈ V ∧ 0 < m := by
  induction h with
  | start => simp
  | step _ _ ih => exact ⟨mem_insert_self _ _,by omega⟩

/-- 在 starUpper 的最后两步之前停止。 -/
theorem shortPrefix (h : Star V m s) (r : ℕ) :
    ∃ W, LucasFusion.Chain {1} W (r+2*m+s) ∧ 2^r*P m ∈ W := by
  let u := 2^r
  obtain ⟨v,c,get⟩ := ladder (mem_singleton_self (1 : ℕ)) r
  have hu : u ∈ v := by simpa [term,u] using get _ le_rfl
  obtain ⟨w,d,all,_⟩ := liftStar h hu
  obtain ⟨hm,pm⟩ := lastStar h
  have hx := all _ hm
  have a := (c.seq d).seq (.step hx hx)
  have b := a.seq (.step (mem_insert_self _ _) (mem_insert_of_mem (d.sub hu)))
  rw [show u*R m+u*R m+u = u*P m by unfold P; ring,
    show r+(2*m-2+s)+1+1 = r+2*m+s by omega] at b
  exact ⟨_,b,mem_insert_self _ _⟩

/-- 直接消费已有余数，不再调用二进制求幂。 -/
def afterHalf (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) (v : ℕ) : Report :=
  if v = 1 then Reuse.scan auth n a l ((n-1)/2) 1 1 true
  else Reuse.retain auth n 2 v false fun _ =>
    Reuse.scan auth n a l (n-1) 2 (BitRace.EF.Criterion.LargeOrder.accumulate n 1 v) true

def afterRoot (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) (x : ℕ) : Report :=
  afterHalf auth n a l (LiftReuse.finish n x)

theorem same (auth : ℕ → Bool) (l : List ℕ) :
    afterRoot auth n a l (a^((n-1)/6)%n) = LiftReuse.resume auth n a l := by
  simp only [afterRoot,afterHalf,LiftReuse.resume,LiftReuse.part,BitRace.EF.Criterion.Binary.value]

/-- 取同一个余数供三条路径使用，报告保留两种首指数各自的记录。 -/
theorem linked {M : ℕ} {z : Bits} (hm : 131072 ≤ M)
    (live : Dispatch.reached 16384 M n z) (eq : n = candidate r (2*m+1))
    (h : Star V m s) (auth : ℕ → Bool) (l : List ℕ) :
    let a := LiveReuse.value n z
    ∃ Y : Finset ℕ, Run (fun x y => x*y%n) {a^1%n} Y (r+2*m+s) ∧
      ∃ x ∈ Y, x = a^((n-1)/6)%n ∧
        LiftReuse.test auth n a l = withPower ((n-1)/6) (afterRoot auth n a l x) ∧
        Reuse.test auth n a (2::l) = withPower ((n-1)/2) (afterRoot auth n a l x) := by
  intro a
  obtain ⟨W,c,hw⟩ := shortPrefix h r
  have run := LucasFusion.replay c a n
  rw [image_singleton] at run
  have hd : n-1 = 6*(2^r*P m) := eq ▸ six r m
  rw [show 2^r*P m = (n-1)/6 by omega] at hw
  refine ⟨_,run,_,mem_image_of_mem _ hw,rfl,?_,?_⟩
  · rw [same]; rfl
  · rw [same]; exact LiftReuse.on_frame hm live (by omega) auth l

/-- 若以 2 为首项，则直接复用稀疏半幂。首项及所有后续字段逐字一致。 -/
theorem direct {M : ℕ} {z : Bits} (hm : 131072 ≤ M)
    (live : Dispatch.reached 16384 M n z) (eq : n = candidate r (2*m+1))
    (auth : ℕ → Bool) (l : List ℕ) :
    let a := LiveReuse.value n z
    ∃ Y : Finset ℕ, Run (fun x y => x*y%n) {a^1%n} Y (r+(2*m+1)+1) ∧
      ∃ v ∈ Y, v = a^((n-1)/2)%n ∧
        Reuse.test auth n a (2::l) = withPower ((n-1)/2) (afterHalf auth n a l v) := by
  intro a
  obtain ⟨W,c,hw⟩ := halfUpper r (2*m+1)
  have run := LucasFusion.replay c a n
  rw [image_singleton] at run
  have hd : 6 ∣ n-1 := ⟨_,eq ▸ six r m⟩
  have hn : 1 < n := Nat.lt_size.mp (show 1 < n.size by have := live.1; omega)
  rw [show half r (2*m+1) = (n-1)/2 by rw [eq,candidate]; omega] at hw
  refine ⟨_,run,_,mem_image_of_mem _ hw,rfl,?_⟩
  rw [LiftReuse.on_frame hm live hd,LiftReuse.resume,LiftReuse.recover hn hd]
  rfl

/-- 平移链不必已经计算半幂。用较大端点自身的位长与两端位重计费。 -/
theorem shifted {A B j : ℕ} (hk : 0 < k) (ht : 2^t ≤ k)
    (c : LucasFusion.Chain {1} W s) (ha : A ∈ W) (hb : B ∈ insert 0 W)
    (hj : j.Coprime 3) (eq : 3*A = 3*B+j*half r k) :
    5*(r+k)+t ≤ 5*s+10 := by
  have obs := generalWeight (r := r) (w := 2) (m := 2^t) hk (by decide : 1 < 3)
    (by decide) (by decide) (by omega) hj eq
  have u := weightBound c ha ha
  have v : A^5 * wt B ≤ 32^s := by
    rcases mem_insert.mp hb with rfl | h
    · simp [show wt 0 = 0 by decide]
    exact weightBound c ha h
  have pos : 0 < j := by by_contra! e; rw [show j = 0 by omega] at hj; revert hj; decide
  have base : 2^(r+k) ≤ 3*A := by
    have hh := Nat.le_mul_of_pos_left (half r k) pos
    rw [eq,pow_add]
    exact (Nat.mul_le_mul_left (2^r) (Nat.le_succ _)).trans (hh.trans (Nat.le_add_left _ _))
  have h : 2^(5*(r+k)+t) ≤ 2^(5*s+10) := by
    rw [pow_add, mul_comm 5 (r+k), pow_mul 2 (r+k) 5, pow_add 2 (5*s) 10, pow_mul 2 5 s]
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left base 5) obs).trans
    rw [mul_pow]
    change 3^5*A^5*(2*(wt A+wt B)) ≤ 32^s*1024
    nlinarith only [u,v,Nat.zero_le (32^s)]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/-- 将差额与直接半幂比较，允许短幂链从未生成半幂。 -/
theorem gap {A B j d : ℕ} (big : 2^(5*d+16) ≤ k)
    (c : LucasFusion.Chain {1} W s) (ha : A ∈ W) (hb : B ∈ insert 0 W)
    (hj : j.Coprime 3) (eq : 3*A = 3*B+j*half r k) : r+k+1+d < s := by
  have hk := lt_of_lt_of_le (Nat.two_pow_pos _) big
  have := shifted hk big c ha hb hj eq
  omega

/-- 只对每个收费节点都单独写满一行的实现作结论。 -/
theorem shifted_bill {A B j T : ℕ} (hk : 0 < k)
    (c : LucasFusion.Chain {1} W s) (ha : A ∈ W) (hb : B ∈ insert 0 W)
    (hj : j.Coprime 3) (eq : 3*A = 3*B+j*half r k)
    (hn : n = candidate r k) (big : 300 ≤ n.size)
    (pay : n.size*(s-n.size/3) ≤ T) : 15*n.size^2 < 23*T := by
  have len := shifted hk (show 2^0 ≤ k by simpa) c ha hb hj eq
  have bound : n.size ≤ r+k+2 := by
    apply Nat.size_le.mpr
    have hk' : 1 < (2:ℕ)^k := Nat.one_lt_pow hk.ne' (by decide)
    have hh := Nat.mul_lt_mul_of_pos_left hk' (Nat.two_pow_pos r)
    rw [hn,candidate,half,pow_add,pow_add]
    nlinarith
  have ht : 15*n.size < 23*(s-n.size/3) := by omega
  have hh := Nat.mul_lt_mul_of_pos_left ht (by omega : 0 < n.size)
  nlinarith only [hh,pay]

/-- 即使短幂已经在手，总幂失败仍排除强、弱两种负一捷径。 -/
theorem fallback {z : Bits} {M : ℕ} (hm : 131072 ≤ M) (bad : LiveReuse.Bad M n z)
    (hd : 6 ∣ n-1) :
    let x := (LiveReuse.value n z)^((n-1)/6)%n
    x ≠ n-1 ∧ (x^2+1)%n ≠ x := by
  intro x
  have hb := bad.live.1
  have hn : 1 < n := Nat.lt_size.mp (show 1 < n.size by omega)
  suffices ¬ (x = n-1 ∨ (x^2+1)%n = x) from not_or.mp this
  intro root
  have neg := LiftReuse.negative hn root
  apply bad.fail
  conv_lhs => arg 1; arg 2; rw [show n-1 = ((n-1)/6*3)*2 by omega]
  rw [pow_mul,pow_mul,Nat.pow_mod _ 2,Nat.pow_mod _ 3,neg]
  exact Reuse.square_ok hn rfl

open LiveReuse

private theorem periodic (u : ℕ) :
    259 ∣ 2^(8+36*u)+3 ∧ (2^(8+36*u)+3)%36 = 7 := by
  have e : 2^(8+36*u) ≡ 256 [MOD 259] := by
    rw [pow_add,pow_mul]
    simpa using ((show (2:ℕ)^36 ≡ 1 [MOD 259] by decide).pow u).mul_left 256
  have f : 2^(8+36*u) ≡ 256 [MOD 36] := by
    clear e
    induction u with
    | zero => exact Nat.ModEq.refl _
    | succ u ih =>
      rw [show 8+36*(u+1) = 8+36*u+36 by omega,pow_add]
      exact (ih.mul_right _).trans (by decide)
  exact ⟨Nat.modEq_zero_iff_dvd.mp ((e.add_right 3).trans (by decide)), f.add_right 3⟩

/-- 同一输入与真实缩放字。固定因子使这个例子只适用于没有额外轮筛的入口。 -/
theorem actual (M b : ℕ) (hm : 131072 ≤ M) :
    ∃ m n z, b < m ∧ n = candidate 0 (2*m+1) ∧ b < n.size ∧
      ¬ n.Prime ∧ Bad M n z ∧ value n z ≡ 2 [MOD 259] ∧
      ∀ auth l, LiftReuse.test auth n (value n z) l = ⟨false,[(n-1)/6],[],none⟩ := by
  let u := M+b
  let m := 3+18*u
  let n := 2^(8+36*u)+3
  have eq : n = candidate 0 (2*m+1) := by
    unfold n
    rw [show 8+36*u = 2*m+1+1 by unfold m; omega,pow_succ,candidate,LucasBarrier.half]
    ring
  have hb : M+b < n.size := by
    apply Nat.lt_size.mpr
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show M+b ≤ 8+36*u by unfold u; omega)).trans (Nat.le_add_right _ _)
  have ⟨he,hn⟩ : 259 ∣ n ∧ n%36 = 7 := periodic u
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  have hw : 1*259 ≤ 2^(WordScan.width n.size) :=
    le_trans (by decide : 1*259 ≤ 2^9)
      (Nat.pow_le_pow_right (by decide) (by unfold WordScan.width; omega))
  obtain ⟨y,hy,ht,_,hr⟩ := MarkedCRT.choose (by decide) (by decide) (by decide) hw (radix n)
  obtain ⟨z,hz,hzy⟩ := encode hy ht
  have hx : Marked.base z = 8*y+3 := by rw [Marked.base,hzy]
  rw [← hx] at hr
  have cr : (radix n).Coprime n := by
    unfold radix
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr ho
  have ha : Marked.base z ≡ value n z*radix n [MOD n] := represented ho.pos cr
  have cop := (Nat.Coprime.of_dvd_right he cr).symm.gcd_eq_one
  have hv : value n z ≡ 2 [MOD 259] :=
    Nat.ModEq.cancel_right_of_coprime cop ((ha.of_dvd he).symm.trans hr)
  have live : Dispatch.reached 16384 M n z := by
    refine ⟨by omega,ho,hz,decide_eq_false ?_⟩
    intro h
    have e := ((hv.pow 12).mul hr).symm.trans ((Nat.ModEq.of_dvd he h).trans hr)
    rw [← mul_assoc] at e
    exact (show ¬ (2:ℕ)^12*2 ≡ 2 [MOD 259] by decide) (Nat.ModEq.cancel_right_of_coprime cop e)
  have fail : (value n z)^(n-1) ≡ 64 [MOD 259] := by
    apply (hv.pow _).trans
    rw [show n-1 = 36*(n/36)+6 by omega,pow_add,pow_mul]
    simpa using ((show (2:ℕ)^36 ≡ 1 [MOD 259] by decide).pow (n/36)).mul_right 64
  have bad := by_factor hm live he (by decide) (by
    change _ % 259 = 64 % 259 at fail
    rw [fail]; decide)
  exact ⟨m,n,z,by unfold m u; omega,eq,by omega,composite bad,bad,hv,
    LiftReuse.failed hm bad (by omega)⟩

/-- 同一放行字，直接半幂报告拒绝。任何显式六分之一幂链在立方前已多出任意指定步数。 -/
theorem separation (M d : ℕ) (hm : 131072 ≤ M) :
    ∃ m n z, n = candidate 0 (2*m+1) ∧ ¬ n.Prime ∧ Bad M n z ∧
      (∀ auth l, Reuse.test auth n (value n z) (2::l) = ⟨false,[(n-1)/2],[],none⟩) ∧
      (∀ auth l, LiftReuse.test auth n (value n z) l = ⟨false,[(n-1)/6],[],none⟩) ∧
      ∀ W s, LucasFusion.Chain {1} W s → (n-1)/6 ∈ W → (2*m+1)+1+d < s := by
  obtain ⟨m,n,z,hl,eq,_,np,bad,_,short⟩ := actual M (2^(5*d+16)) hm
  refine ⟨m,n,z,eq,np,bad,fun auth l => LiveReuse.half bad hm auth (fun _ => l),short,?_⟩
  intro W s c ha
  have he : 3*((n-1)/6) = 3*0+1*LucasBarrier.half 0 (2*m+1) := by
    rw [eq,six,LucasBarrier.half,LucasBarrier.factor]
    simp only [pow_zero,one_mul]; omega
  simpa using gap (d := d) (by omega) c ha (mem_insert_self _ _) (by decide) he

end BitRace.Replay.Composite.LucasLink
