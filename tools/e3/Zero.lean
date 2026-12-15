import BitRace.PrefixOrder

/-! 按需认证的末次互素性检查可用非零比较替代。保留所有差值的模乘。 -/
namespace BitRace.ShortOrder.Prefix.Zero

open BitRace.EF.Criterion BitRace.EF.Criterion.LargeOrder

variable {n a e f c q k D : ℕ} {l : List ℕ} {seen : Bool} {auth : ℕ → Bool}

/-- 记录每个素因子的差值在 n 的所有约数上的消失性。 -/
def Vanish (n a e f c : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ f → ∀ D : ℕ, D ∣ n → D ∣ a^(e/r)-1 → D ∣ c

theorem drop (h : Vanish n a (e*q) f c) (hf : f ∣ e) : Vanish n a e f c := by
  intro r hr hd D hD hit
  have dv : e/r ∣ e*q/r := by
    rw [mul_comm e, Nat.mul_div_assoc q (hd.trans hf)]
    exact dvd_mul_left _ _
  exact h r hr hd D hD (hit.trans (Nat.pow_sub_one_dvd_pow_sub_one _ dv))

theorem keep (hn : 1 < n) (ha : 0 < a) (hq : q.Prime) (h : Vanish n a (e*q) f c) :
    Vanish n a (e*q) (f*q) (accumulate n c (a^e%n)) := by
  intro r hr hd D hD hit
  have h₀ : a^e%n+n ≡ a^e [MOD n] := by simp [Nat.ModEq]
  have h₁ := Nat.ModEq.sub_right (by omega : 1 ≤ a^e%n+n) (Nat.one_le_pow _ _ ha) h₀
  have h₂ : accumulate n c (a^e%n) ≡ c*(a^e-1) [MOD n] :=
    (Nat.mod_modEq _ _).trans (h₁.mul_left c)
  apply (h₂.dvd_iff hD).mpr
  rcases hr.dvd_mul.mp hd with hf|he
  · exact dvd_mul_of_dvd_left (h r hr hf D hD hit) _
  · rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp he,Nat.mul_div_cancel _ hq.pos] at hit
    exact dvd_mul_of_dvd_right hit _

/-- 若 c 非零，选一个未消失的素幂。对所有 q 共用该素幂下面的同一个素数。 -/
theorem nonzero (hn : 1 < n) (ha : 0 < a) (he : e ∣ n-1) (hf : f ∣ e)
    (big : Long n f) (unit : a^e ≡ 1 [MOD n]) (v : Vanish n a e f c)
    (hc : c < n) (ne : c ≠ 0) : n.Prime := by
  have hnd : ¬ n ∣ c := Nat.not_dvd_of_pos_of_lt (by omega) hc
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hnd
  push Not at hnd
  obtain ⟨p,t,hp,hD,miss⟩ := hnd
  have ht : 0 < t := by by_contra! h; simp [show t = 0 by omega] at miss
  have hv : p ∣ n := (dvd_pow_self _ ht.ne').trans hD
  have hp' : Fact p.Prime := ⟨hp⟩
  have hf' : 0 < f := Nat.pos_of_dvd_of_pos (hf.trans he) (by omega)
  obtain ⟨k,hk⟩ := hf
  let x := (a : ZMod p)^k
  have root : x^f = 1 := by
    unfold x
    rw [← pow_mul,mul_comm,← hk]
    exact power_one_iff.mpr (unit.of_dvd hv)
  have nz : x ≠ 0 := by
    intro h
    rw [h,zero_pow hf'.ne'] at root
    exact zero_ne_one root
  have ord : orderOf x = f := by
    apply orderOf_eq_of_pow_and_pow_div_prime root
    intro q hq hqf eq
    have qe : q ∣ e := by rw [hk]; exact dvd_mul_of_dvd_left hqf _
    have nc : ¬ q ∣ p^t := by
      intro h
      have co := Nat.Coprime.of_dvd (h.trans hD) (qe.trans he)
        ((Nat.coprime_self_sub_right (show 1 ≤ n by omega)).mpr (Nat.coprime_one_right _))
      exact hq.ne_one (co.eq_one_of_dvd (dvd_refl _))
    have main : (a^(e/q))^q ≡ 1 [MOD p^t] := by
      rw [← pow_mul,Nat.div_mul_cancel qe]
      exact unit.of_dvd hD
    have diff : ¬ a^(e/q) ≡ 1 [MOD p^t] := fun h =>
      miss (v q hq hqf _ hD ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha)).mp h.symm))
    obtain ⟨d,hd,hv',bad⟩ := visible_root nc hq (by positivity) main diff
    rw [(Nat.prime_dvd_prime_iff_eq hd hp).mp (hd.dvd_of_dvd_pow hv')] at bad
    apply bad
    apply power_one_iff.mp
    rw [hk,mul_comm f,Nat.mul_div_assoc k hqf,pow_mul]
    exact eq
  have fd : f ∣ p-1 := by
    rw [← ord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have fn : f ∣ n-1 := by rw [hk] at he; exact (dvd_mul_right _ k).trans he
  obtain ⟨u,hu⟩ := fn
  by_contra bad
  obtain ⟨d,hd,_,lo,h⟩ := small_divisor hn bad (show n = f*u+1 by omega) hp hv fd
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hd) h
  exact (long_enough big).not_ge ((Nat.pow_le_pow_left (by omega : f ≤ d) 2).trans lo)

def last (n a e c : ℕ) (seen : Bool) : Bool :=
  if c = 0 then false else seen || (Binary.compute n a e).1 == 1

/-- 提前判零。积为零时，后面所有保留都无法将它变回非零。 -/
def run (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) (e f c : ℕ) (seen : Bool) : Bool :=
  if Long n f then last n a e c seen
  else if Long n e then
    match l with
    | [] => false
    | q :: rest =>
      if 2 ≤ q ∧ q ∣ e ∧ f ∣ e/q then
        let v := (Binary.compute n a (e/q)).1
        if v = 1 then run auth n a rest (e/q) f c true
        else if auth q then
          let t := accumulate n c v
          if t = 0 then false else run auth n a rest e (f*q) t seen
        else false
      else false
  else false

def check (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) : Bool :=
  if 0 < a ∧ a < n then run auth n a l (n-1) 1 1 false else false

def Agrees (r : Report) (b : Bool) : Prop :=
  r.yes = b ∧ ∀ t, r.gcd = some t → b = decide (t ≠ 0)

theorem pay_ok (hn : 1 < n) (ha : 0 < a) (he : e ∣ n-1) (hf : f ∣ e)
    (big : Long n f) (unit : a^e ≡ 1 [MOD n]) (v : Vanish n a e f c)
    (hc : c < n) (paid : n.Prime → n.Coprime c) :
    Agrees (pay n c) (decide (c ≠ 0)) := by
  have h : n.Coprime c ↔ c ≠ 0 := by
    constructor
    · rintro h rfl
      exact (ne_of_gt hn) (h.eq_one_of_dvd (dvd_zero _))
    · exact fun ne => paid (nonzero hn ha he hf big unit v hc ne)
  simp [Agrees,pay,h]

theorem finish_ok (hn : 1 < n) (ha : 0 < a) (he : e ∣ n-1) (hf : f ∣ e)
    (big : Long n f) (old : Pending n a e f c seen) (v : Vanish n a e f c)
    (hc : c < n) : Agrees (finish n a e c seen) (last n a e c seen) := by
  have h (u : a^e ≡ 1 [MOD n]) := pay_ok hn ha he hf big u v hc (old.track u).paid
  cases seen
  · simp only [finish,last,Bool.false_eq_true,↓reduceIte,Bool.false_or,Binary.value]
    split
    next heq =>
      have u : a^e ≡ 1 [MOD n] := by rwa [Nat.ModEq,Nat.mod_eq_of_lt hn]
      have h' := h u
      by_cases hz : c = 0 <;> simpa [Agrees,withPower,heq,hz] using h'
    next heq => simp [Agrees,withPower,reject,heq]
  · have h' := h (old.valid rfl)
    by_cases hz : c = 0 <;> simpa [finish,last,hz] using h'

theorem zero_reject (l : List ℕ) (e f : ℕ) (seen : Bool) :
    run auth n a l e f 0 seen = false := by
  induction l generalizing e f seen with
  | nil => simp [run,last]
  | cons q l ih => simp [run,last,accumulate,ih]

theorem scan_ok (hn : 1 < n) (ha : 0 < a) (he : e ∣ n-1) (hf : f ∣ e)
    (safe : ∀ q, auth q = true → Nat.Prime q)
    (old : Pending n a e f c seen) (v : Vanish n a e f c) (hc : c < n) :
    Agrees (scan auth n a l e f c seen) (run auth n a l e f c seen) := by
  induction l generalizing e f c seen with
  | nil =>
    rw [scan,run]
    split
    next big => exact finish_ok hn ha he hf big old v hc
    next => split <;> simp [Agrees,reject]
  | cons q l ih =>
    rw [scan,run]
    split
    next big => exact finish_ok hn ha he hf big old v hc
    split
    case isFalse => simp [Agrees,reject]
    simp only [Binary.value]
    split
    case isFalse => simp [Agrees,reject]
    next allow =>
      obtain ⟨_,dv,fd⟩ := allow
      have eq := Nat.div_mul_cancel dv
      have old' : Pending n a (e/q*q) f c seen := by rwa [eq]
      have v' : Vanish n a (e/q*q) f c := by rwa [eq]
      split
      next hit =>
        have u : a^(e/q) ≡ 1 [MOD n] := by rwa [Nat.ModEq,Nat.mod_eq_of_lt hn]
        exact ih ((Nat.div_dvd_of_dvd dv).trans he) fd (on_drop fd old' u) (drop v' fd) hc
      next miss =>
        split
        case isFalse => simp [Agrees,withPower,withCheck,reject]
        next good =>
          have no : ¬ a^(e/q) ≡ 1 [MOD n] := by rwa [Nat.ModEq,Nat.mod_eq_of_lt hn]
          have hq := safe q good
          have h₁ := on_keep hn ha hq old' no
          have h₂ := keep hn ha hq v'
          have h₃ := Nat.mul_dvd_mul_right fd q
          rw [eq] at h₁ h₂ h₃
          have hh := ih he h₃ h₁ h₂ (Nat.mod_lt _ (by omega))
          split
          next hz => rw [hz,zero_reject] at hh; rw [hz]; exact hh
          next => exact hh

theorem spec (safe : ∀ q, auth q = true → Nat.Prime q) :
    Agrees (test auth n a l) (check auth n a l) := by
  rw [test,check]
  split
  next ok =>
    exact scan_ok (by omega) ok.1 (dvd_refl _) (one_dvd _) safe (start _ _ _)
      (fun r hr hd => (hr.ne_one (Nat.dvd_one.mp hd)).elim) (by omega)
  next => simp [Agrees,reject]

theorem check_eq (safe : ∀ q, auth q = true → Nat.Prime q) :
    check auth n a l = (test auth n a l).yes := (spec safe).1.symm

theorem final_zero (safe : ∀ q, auth q = true → Nat.Prime q) (bad : ¬ n.Prime)
    (hit : (test auth n a l).gcd = some c) : c = 0 := by
  by_contra ne
  obtain ⟨eq,h⟩ := spec (n := n) (a := a) (l := l) safe
  exact bad (sound safe (eq.trans ((h c hit).trans (decide_eq_true ne))))

end BitRace.ShortOrder.Prefix.Zero
