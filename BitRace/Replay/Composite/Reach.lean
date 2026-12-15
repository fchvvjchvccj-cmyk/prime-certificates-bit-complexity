import BitRace.Replay.Composite.DyadicFamily

/-! 同一台机器上，命中和漏过均可走满开方路径。 -/
namespace BitRace.Replay.Composite.Dyadic

open Radix Radix.Pre
noncomputable section

variable {n m r f p s K k : ℕ} [NeZero m]

def guard (m : ℕ) [NeZero m] := Screen.join (Screen.wheel m) Sparse.guard

def longest (K b : ℕ) := (12*blocks (2*K) b+7)*(36*height K b+2)

theorem longest_bound (n K : ℕ) : work K n ≤ longest K n.size := by
  unfold longest work Pre.cost
  apply Nat.mul_le_mul_right
  unfold passes trips
  split <;> first | omega | split <;> omega

theorem reach (hf : f = 2^(r+1)) (he : n = f*(f*p+s)+1) (hp : 0 < p)
    (hs : s%2 = 1) (hl : s ≤ f) (hd : m ∣ f*p+s) (hq : 4*p ≤ s^2) :
    n%2 = 1 ∧ blocked (guard m) n = false ∧ factor n = f ∧
    (∀ K, work K n = longest K n.size) ∧
    (hit n = true ↔ Roots s p) := by
  have hf' : 0 < f := by rw [hf]; positivity
  have even (x : ℕ) : (f*x)%2 = 0 := by
    rw [hf,pow_succ,mul_comm (2^r),mul_assoc]
    omega
  have ho : n%2 = 1 := by have := even (f*p+s); omega
  have hu : (f*p+s)%2 = 1 := by have := even p; omega
  have hu' : 1 < f*p+s := by have := Nat.mul_pos hf' hp; omega
  have hn : 1 < n := by have := Nat.mul_pos hf' (show 0 < f*p+s by omega); omega
  have hq' : factor n = f := by
    exact (unique (u := (f*p+s)/2) (r := r) ho hn
      (by rw [← hf,show 2*((f*p+s)/2)+1=f*p+s by omega]; exact he)).trans hf.symm
  have hw : ¬ Screen.Block m n := by
    rintro (h|⟨_,h⟩)
    · omega
    apply h
    apply Nat.coprime_of_dvd
    intro a ha han ham
    have ht := dvd_mul_of_dvd_right (ham.trans hd) f
    have : a ∣ 1 := by simpa [he] using Nat.dvd_sub han ht
    exact ha.ne_one (Nat.eq_one_of_dvd_one this)
  have hz : ¬ Sparse.guard.blocks n := by
    intro h
    obtain ⟨a,_,ha⟩ := (Sparse.recognize ho).mp (of_decide_eq_true h)
    have hv : f*p+s ∣ 2^(3*a) := by
      unfold Late.N at ha
      exact ⟨f,by rw [mul_comm (f*p+s) f]; omega⟩
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hv
    cases i with
    | zero => simp at hi; omega
    | succ i => rw [hi,pow_succ] at hu; omega
  have hm : ¬ (guard m).blocks n := by
    rw [guard,Screen.join_iff,Screen.wheel_iff ho]
    exact not_or.mpr ⟨hw,hz⟩
  have hn' : n-1 = f*(f*p+s) := by omega
  have he' : f*p+s-1 = (s-1)+f*p := by omega
  have ha : sumKey f (f*p+s) = s := by
    rw [sumKey,he',Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : s-1 < f)]
    omega
  have hb : prodKey f (f*p+s) = p := by
    rw [prodKey,he',Nat.add_mul_div_left _ _ hf',Nat.div_eq_of_lt (by omega : s-1 < f),zero_add]
  refine ⟨ho,by simp [blocked,hm,hn.ne'],hq',fun K => ?_,?_⟩
  · have hr : ready f (f*p+s) := by rw [ready,ha,hb]; exact ⟨hq,hp⟩
    rw [work,Pre.cost,passes,hq',hn',Nat.mul_mod_right,Nat.mul_div_cancel_left _ hf',
      ite_eq_left rfl,trips,ite_eq_left hr,longest]
    ring
  · rw [hit,output,hq',hn',Nat.mul_mod_right,Nat.mul_div_cancel_left _ hf',
      ite_eq_left rfl,result,Digits.test_iff,Hit,mul_zero,add_zero,Nat.sub_zero]
    change (0 < prodKey f (f*p+s) ∧ Roots (sumKey f (f*p+s)) (prodKey f (f*p+s))) ↔ _
    rw [ha,hb,and_iff_right hp]

theorem gap {t : ℕ} (ht : 16*m ≤ t) :
    4*(2*m^2*(t^2+3*t+3)+m) ≤ (m*(3*t+5))^2 ∧
      ¬ Roots (m*(3*t+5)) (2*m^2*(t^2+3*t+3)+m) := by
  let a := m*(t+3)
  let p := 2*m^2*(t^2+3*t+3)+m
  let s := m*(3*t+5)
  have hm := NeZero.pos m
  have he : s^2+(8*m^2+4*m) = a^2+4*p := by unfold s a p; ring
  have ha : 8*m^2+4*m+1 < 2*a := by unfold a; nlinarith
  have hl : 4*p ≤ s^2 := by nlinarith [show 0 < a by omega]
  refine ⟨hl,?_⟩
  rintro ⟨_,d,hd,_⟩
  change d^2+4*p = s^2 at hd
  have : d < a := by nlinarith
  nlinarith [Nat.pow_le_pow_left (show d+1 ≤ a by omega) 2]

theorem both (hm : m%2 = 1) (b : ℕ) (want : Bool) :
    ∃ n : ℕ, b < n.size ∧ n%2 = 1 ∧ ¬ n.Prime ∧ blocked (guard m) n = false ∧
      (∀ K, work K n = longest K n.size) ∧ hit n = want := by
  let i := b+16*m
  let t := 2^(i+1)
  let f := t^2
  have hm' := NeZero.pos m
  have ht : b+16*m < t := by have := Nat.lt_two_pow_self (n := i+1); unfold t i at *; omega
  have ht' : t%2 = 0 := by unfold t; rw [pow_succ]; omega
  have hf : f = 2^(2*i+1+1) := by unfold f t; rw [← pow_mul]; congr 1; omega
  have hw : 2^b < f := by rw [hf]; apply Nat.pow_lt_pow_right (by decide); unfold i; omega
  have hsize (n p s : ℕ) (he : n = f*(f*p+s)+1) (hs : 0 < s) : b < n.size := by
    have := Nat.le_mul_of_pos_right f (by omega : 0 < f*p+s)
    exact Nat.lt_size.mpr (by omega)
  cases want with
  | true =>
    let n := (f*m+1)*(f*(2*m)+1)
    have he : n = f*(f*(2*m^2)+3*m)+1 := by unfold n; ring
    obtain ⟨ho,hs,hq,hc,hh⟩ := reach (m := m) hf he (by positivity) (by omega)
      (by unfold f; nlinarith) ⟨f*(2*m)+3,by ring⟩
      (by nlinarith)
    have hx := hh.mpr (roots_iff.mpr ⟨m,2*m,hm',by omega,by omega,by ring⟩)
    have hn : 0 < n := by omega
    exact ⟨n,hsize _ _ _ he (by omega),ho,Pre.sound hn (by rw [hq,hf]; positivity) hx,hs,hc,hx⟩
  | false =>
    let x := m*(f+3*t+3)
    let n := (f*x+1)*(f*(2*m)+1)
    have he : n = f*(f*(2*m^2*(t^2+3*t+3)+m)+m*(3*t+5))+1 := by unfold n x f; ring
    have ⟨hl,hr⟩ := gap (show 16*m ≤ t by omega)
    have hd : m ∣ f*(2*m^2*(t^2+3*t+3)+m)+m*(3*t+5) :=
      ⟨f*(2*m*(t^2+3*t+3)+1)+(3*t+5),by ring⟩
    have hs : (m*(3*t+5))%2 = 1 := by rw [Nat.mul_mod,hm]; omega
    obtain ⟨ho,hb,_,hc,hh⟩ := reach (m := m) hf he (by positivity) hs
      (by unfold f; nlinarith [Nat.mul_le_mul_right t (show 16*m ≤ t by omega)]) hd hl
    have hp : ¬ n.Prime := by
      have hx : 1 < f*x+1 := Nat.lt_add_of_pos_left (by unfold x f; positivity)
      have hy : 1 < f*(2*m)+1 := Nat.lt_add_of_pos_left (by unfold f; positivity)
      intro h
      rcases (Nat.dvd_prime h).mp (show f*x+1 ∣ n from ⟨_,rfl⟩) with h'|h'
      · omega
      · exact (lt_mul_of_one_lt_right (by omega : 0 < f*x+1) hy).ne h'
    exact ⟨n,hsize _ _ _ he (by positivity),ho,hp,hb,hc,Bool.eq_false_iff.mpr (mt hh.mp hr)⟩

/-- 两条路径有相同的确定性前缀时间。漏过时必须再支付实际后端时间。 -/
theorem attainable {V : Type} [Fintype V] [NeZero K]
    (B : Backend K (guard m) V)
    (e : Addr (Core K (Screen.Reg m × Sparse.Phase) V ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (hm : m%2 = 1) (b : ℕ) (want : Bool) :
    ∃ n : ℕ, b < n.size ∧ n%2 = 1 ∧ ¬ n.Prime ∧ blocked (guard m) n = false ∧
      hit n = want ∧ ∀ c : Bits, ((plan B).plan.machine e).v n c =
        setup K n + 2 + (longest K n.size + (if want then 1 else (B.tree n).time c)) := by
  obtain ⟨n,hl,ho,hp,hw,hc,hh⟩ := both hm b want
  exact ⟨n,hl,ho,hp,hw,hh,fun c => by rw [clock B e ho,hw,hc,hh]; rfl⟩

/-- 立方范围内，漏过的合数不会有二幂阶见证。不能据此免费得到无见证证明。 -/
theorem no_witness (ho : n%2 = 1) (hn : 1 < n) (hp : ¬ n.Prime) (hh : hit n = false)
    (hc : n < (factor n)^3) (hr : factor n = 2^(r+1)) (y : ℕ) :
    ¬ BitRace.EF.Criterion.PowerWitness n 2 r y := by
  have hm := (spec ho hn).2.2.1
  have he := Pre.identity (by omega : 0 < n) hm
  rw [hit,output,ite_eq_left hm,hr] at hh
  rw [hr] at hc he
  intro hw
  exact hp (cubic_power Nat.prime_two he hc hw (fun h => by
    have := Digits.test_iff.mpr h
    exact Bool.false_ne_true (hh.symm.trans this)))

end
end BitRace.Replay.Composite.Dyadic
