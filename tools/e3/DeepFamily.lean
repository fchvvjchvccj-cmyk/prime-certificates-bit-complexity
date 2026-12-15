import tools.e3.DeepWord

/-! 对事先给定的任意正轮模数构造合数。大素因子仅供证明，不提供给机器。 -/
namespace BitRace.Replay.Composite.DeepHalf

open LiveReuse BitRace.Marked.MontGuard
variable {n p m v t c i x k b M : ℕ}

structure Trap (n p m : ℕ) : Prop where
  big : 131072 ≤ n.size
  odd : Odd n
  comp : ¬ n.Prime
  three : Nat.Coprime 3 n
  wheel : m.Coprime n
  residue : m ∣ n-1
  small : ∀ a : ℕ, 0 < a → a ≤ 1024 → a ∣ m
  pos : 0 < m
  prime : p.Prime
  huge : 1024^(12*m) < p
  dv : p ∣ n
  exp : n-1 ≡ m [MOD p-1]
  power : ∃ t v : ℕ, n-1=3^(2*t)*v ∧ v < 3^t

private theorem orderPeriod (_h : 0 < m) (hc : Nat.Coprime 3 m) (hd : m.totient ∣ k) :
    3^k ≡ 1 [MOD m] := by
  obtain ⟨j,rfl⟩ := hd
  rw [pow_mul]
  simpa only [one_pow] using (Nat.ModEq.pow_totient hc).pow j

private theorem choosePrime (hm : 0 < m) :
    ∃ p v, Nat.Prime p ∧ 1024^(12*m) < p ∧ 3 < p ∧ Nat.Coprime 3 (p-1) ∧
      0 < v ∧ m ∣ v ∧ v ≡ m [MOD p-1] ∧ p ∣ v+1 := by
  obtain ⟨p,gt,hp,h3⟩ := Nat.forall_exists_prime_gt_and_modEq (1024^(12*m)+m+3)
    (by decide : 3 ≠ 0) (by decide : Nat.Coprime 2 3)
  have nonneg : 0 ≤ (1024:ℕ)^(12*m) := Nat.zero_le _
  change p%3 = 2 at h3
  have cp : Nat.Coprime 3 (p-1) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have cp₁ : p.Coprime m := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm (by omega))
  have cp₂ : p.Coprime (p-1) := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  obtain ⟨v,hv,he⟩ := Nat.chineseRemainder (cp₁.mul_right cp₂) (p-1) m
  have dv : p ∣ v+1 := by
    have hh := hv.add_right 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hh
    exact (hh.dvd_iff dvd_rfl).mpr dvd_rfl
  have lt := Nat.le_of_dvd (by omega : 0 < v+1) dv
  exact ⟨p,v,hp,by omega,by omega,cp,by omega,
    (he.dvd_iff (dvd_mul_right _ _)).mpr dvd_rfl,he.of_dvd (dvd_mul_left _ _),dv⟩

/-- 可在选定 p、v 之后指定任意有限的系数范围。通过延长 t 确保所有系数可一起使用。 -/
theorem constructWith (hm : 0 < m) (small : ∀ a : ℕ, 0 < a → a ≤ 1024 → a ∣ m)
    (b : ℕ) (bound : ℕ → ℕ → ℕ) :
    ∃ n p v, b ≤ n.size ∧ Trap n p m ∧ 3 < p ∧ Odd (v+1) ∧
      8*bound p v ≤ n.size ∧ ∀ c, 0<c → c ≤ bound p v → Nat.Coprime 3 c →
        n ≡ v+1 [MOD c] := by
  obtain ⟨p,v,hp,huge,h3,cp,hv,dm,hv₁,hv₂⟩ := choosePrime hm
  let D := bound p v
  let r := D.factorial*(b+v+p+131072+8*D)
  let t := p.totient*((p-1).totient*r)
  have pt := Nat.totient_pos.mpr hp.pos
  have pu := Nat.totient_pos.mpr (by omega : 0 < p-1)
  have ht : b+v+p+131072+8*D ≤ t :=
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos D)).trans
      ((Nat.le_mul_of_pos_left _ pu).trans (Nat.le_mul_of_pos_left _ pt))
  let n := 3^(2*t)*v+1
  have lt : 2^t ≤ 3^(2*t) :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) t).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hh : t < 2^t := Nat.lt_two_pow_self
  have hn : 2^t ≤ n := (lt.trans (Nat.le_mul_of_pos_right _ hv)).trans (Nat.le_add_right _ _)
  have hb := Nat.lt_size.mpr hn
  have fact : n-1 = 3^(2*t)*v := Nat.add_sub_cancel _ _
  have dv : p ∣ n := by
    have cp' := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) h3)).symm
    have h := orderPeriod hp.pos cp' (k:=2*t) ((dvd_mul_right _ _).trans (dvd_mul_left _ _))
    have eq := (h.mul_right v).add_right 1
    rw [one_mul] at eq
    exact (eq.dvd_iff dvd_rfl).mpr hv₂
  have ex : n-1 ≡ m [MOD p-1] := by
    have d : (p-1).totient ∣ t := (dvd_mul_right _ _).trans (dvd_mul_left _ _)
    have h := orderPeriod (by omega : 0 < p-1) cp (k:=2*t) (d.trans (dvd_mul_left _ _))
    rw [fact]
    exact (h.mul_right v).trans (by rw [one_mul];exact hv₁)
  have unit : (3^(2*t)*v).Coprime n := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have dm₁ : m ∣ 3^(2*t)*v := dm.trans (dvd_mul_left _ _)
  have wheel := Nat.Coprime.of_dvd_left dm₁ unit
  have three := Nat.Coprime.of_dvd_left
    ((dvd_pow_self 3 (by omega : 2*t ≠ 0)).trans (dvd_mul_right _ _)) unit
  have ho := Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_left
    (small 2 (by decide) (by decide)) wheel)
  have comp : ¬ n.Prime := fun pr => (by omega : p ≠ n) ((Nat.prime_dvd_prime_iff_eq hp pr).mp dv)
  have trap : Trap n p m :=
    ⟨by omega,ho,comp,three,wheel,by rw [fact];exact dm₁,small,hm,hp,huge,dv,ex,
      t,v,fact,lt_of_lt_of_le (by omega : v < 2^t) (Nat.pow_le_pow_left (by decide) t)⟩
  have even := (small 2 (by decide) (by decide)).trans dm
  refine ⟨n,p,v,by omega,trap,h3,Nat.odd_iff.mpr (by omega),show 8*D ≤ n.size by omega,?_⟩
  intro c lo up cp'
  have dr : c.totient ∣ r := (Nat.dvd_factorial (Nat.totient_pos.mpr lo)
    ((Nat.totient_le c).trans up)).trans (dvd_mul_right _ _)
  have dt : c.totient ∣ t := (dr.trans (dvd_mul_left _ _)).trans (dvd_mul_left _ _)
  have he := orderPeriod lo cp' (k:=2*t) (dt.trans (dvd_mul_left _ _))
  simpa only [n,one_mul] using (he.mul_right v).add_right 1

theorem construct (hm : 0 < m) (small : ∀ a : ℕ, 0 < a → a ≤ 1024 → a ∣ m)
    (b : ℕ) : ∃ n p, b ≤ n.size ∧ Trap n p m := by
  obtain ⟨n,p,_,sz,h,_⟩ := constructWith hm small b (fun _ _ => 0)
  exact ⟨n,p,sz,h⟩

end BitRace.Replay.Composite.DeepHalf
