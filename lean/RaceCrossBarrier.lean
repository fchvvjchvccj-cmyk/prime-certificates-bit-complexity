import RaceCrossReplay

/-! 前后两侧同时避开固定的额外素因子表，且前驱恰含一层三。
    只对逐项执行并具有互异付费位置的实现给出下界。 -/
namespace BitRace.PlusTrace.Cross
open Band

theorem avoid (L m : ℕ) (hm : Nat.Coprime 72 m) :
    ∃ p > L, p.Prime ∧ p%72=43 ∧ (p-1).Coprime m ∧ (p+1).Coprime m := by
  obtain ⟨a,h₁,h₂⟩ := Nat.chineseRemainder hm 43 2
  have hc : a.Coprime (72*m) :=
    (Lift.transfer h₁ (by decide : Nat.Coprime 43 72)).mul_right
      (Lift.transfer h₂ (hm.of_dvd_left (by decide : 2 ∣ 72)))
  have hm₀ : 0 < m := by
    by_contra! ht
    rw [Nat.eq_zero_of_le_zero ht,Nat.coprime_zero_right] at hm
    omega
  obtain ⟨p,hp,pr,hh⟩ := Nat.forall_exists_prime_gt_and_modEq L (by positivity) hc
  have h₇₂ : p ≡ 43 [MOD 72] := (hh.of_dvd (dvd_mul_right _ _)).trans h₁
  have ht : p ≡ 2 [MOD m] := (hh.of_dvd (dvd_mul_left _ _)).trans h₂
  exact ⟨p,hp,pr,h₇₂,Lift.transfer (Nat.ModEq.sub_right (by omega : 1 ≤ p) (by decide) ht)
    (Nat.coprime_one_left _),Lift.transfer (ht.add_right 1) (hm.of_dvd_left (by decide : 3 ∣ 72))⟩

theorem firstOnly {p B : ℕ} (h : p%72=43) (hb : 1 ≤ B) : Lift.depth B (p-1)=1 := by
  have hl : 1 ≤ Lift.depth B (p-1) :=
    Nat.le_findGreatest (P := fun i => 3^i ∣ p-1) hb (by rw [pow_one];omega)
  by_contra he
  have hd : 9 ∣ p-1 := (pow_dvd_pow (3:ℕ) (by omega : 2 ≤ Lift.depth B (p-1))).trans
    (Lift.depth_dvd B (p-1))
  omega

theorem actual {n B : ℕ} (h : n%72=43) (hb : 1 ≤ B) :
    test B n = !Free.sieve n 4 ((n+1)/4) (width 2 ((n+1)/4) 3) := by
  have hs : Route.ones (((n+1)/4)-1).bits = 0 := by
    let a := (n+1)/8
    have he : (n+1)/4-1=Nat.bit false a := by rw [Nat.bit_val];simp;unfold a;omega
    rw [he,Nat.bits_append_bit _ _ (by simp;unfold a;omega)]
    rfl
  simp [test,dispatch,firstOnly h hb,show n%4=3 by omega,hs,applyRoot,Free.basic,
    show 0<n by omega,show 2^2=(4:ℕ) by decide]

theorem bigCross (b : ℕ) (hb : 64 ≤ b) : 1152*b^4 < (2:ℕ)^b := by
  induction b,hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    have he : (b+1)^4 < 2*b^4 := by
      have hs := Nat.pow_le_pow_left (by omega : 8*(b+1) ≤ 9*b) 4
      have : 0 < b^4 := by positivity
      nlinarith only [hs,this]
    rw [pow_succ (2:ℕ) b]
    omega

theorem wide {p u : ℕ} (hb : 64 < p.size) (he : p+1=4*u) :
    p.size^2 < width 2 u 3 := by
  by_contra! hw
  have hu := covers 2 u (by decide : 0 < 3)
  have ht : 2^(p.size-1) ≤ p := Nat.lt_size.mp (by omega)
  have hx : 2^p.size=2^(p.size-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p.size)]
  have hk := Nat.pow_le_pow_left hw 2
  rw [← pow_mul] at hk
  have hh := bigCross _ hb.le
  rw [show (2^2*(3*width 2 u 3))^2=144*(width 2 u 3)^2 by ring] at hu
  rw [show 2*2=(4:ℕ) by decide] at hk
  omega

theorem paidOver {p u : ℕ} (hb : 64 < p.size) (hl : p.size^2 < width 2 u 3) :
    ∀ t : ℕ, (Fin (width 2 u 3-1) ↪ Fin t) → CM.V p.size < t ∧ CM.U p.size < t := by
  intro t paid
  have ht := Fintype.card_le_of_embedding paid
  simp only [Fintype.card_fin] at ht
  have ht₁ : p.size^2 ≤ t := by omega
  have hu : CM.U p.size < t := by nlinarith [CM.U_upper p.size]
  exact ⟨(CM.V_le_U _).trans_lt hu,hu⟩

theorem barrier (L m : ℕ) (hm : Nat.Coprime 72 m) :
    ∃ p > L, ∃ u, p.Prime ∧ p%72=43 ∧ (p-1).Coprime m ∧ (p+1).Coprime m ∧
      (∀ B, 1 ≤ B → Lift.depth B (p-1)=1) ∧ p+1=4*u ∧ Odd u ∧
      p.size^2 < width 2 u 3 ∧ Free.sieve p 4 u (width 2 u 3) = false ∧
      ∀ t : ℕ, (Fin (width 2 u 3-1) ↪ Fin t) → CM.V p.size < t ∧ CM.U p.size < t := by
  obtain ⟨p,hp,pr,h,h₁,h₂⟩ := avoid (L+2^64) m hm
  let u := (p+1)/4
  have he : p+1=4*u := by unfold u;omega
  have ho : Odd u := Nat.odd_iff.mpr (by unfold u;omega)
  have hb : 64 < p.size := Nat.lt_size.mpr (by omega)
  have hl := wide hb he
  refine ⟨p,by omega,u,pr,h,h₁,h₂,fun _ => firstOnly h,he,ho,hl,Free.clear pr,?_⟩
  exact paidOver hb hl

/-- 两个素因子均可超过任意指定上限，第一段仍然逐项落空。 -/
theorem lateComposite (L m : ℕ) (hm : Nat.Coprime 72 m) :
    ∃ p > L, ∃ q > p, p.Prime ∧ q.Prime ∧
    ∃ n u, n=p*q ∧ n%72=43 ∧ (n-1).Coprime m ∧ (n+1).Coprime m ∧
      n+1=4*u ∧ (∀ B, 1 ≤ B → test B n = false) ∧ n.size^2 < width 2 u 3 ∧
      (∀ i < width 2 u 3-1, proper n (4*(3*(i+1))+1) = false) ∧
      ∀ t : ℕ, (Fin (width 2 u 3-1) ↪ Fin t) → CM.V n.size < t ∧ CM.U n.size < t := by
  obtain ⟨p,hp,pr,h,h₁,h₂⟩ := avoid (L+2^64) m hm
  have hm₀ : 0 < m := by
    by_contra! ht
    rw [Nat.eq_zero_of_le_zero ht,Nat.coprime_zero_right] at hm
    omega
  obtain ⟨q,hq,qr,hh⟩ := Nat.forall_exists_prime_gt_and_modEq (16*p+16)
    (by positivity : 72*m ≠ 0) (Nat.coprime_one_left _)
  let n := p*q
  have hn : n ≡ p [MOD 72*m] := by simpa [n] using hh.mul_left p
  have hn₁ : n ≡ p [MOD m] := hn.of_dvd (dvd_mul_left _ _)
  have hn₂ : n%72=43 := (show n%72=p%72 from hn.of_dvd (dvd_mul_right _ _)).trans h
  have hn₃ : p ≤ n := Nat.le_mul_of_pos_right _ qr.pos
  let u := (n+1)/4
  have he : n+1=4*u := by unfold u;omega
  have hb : 64 < n.size := Nat.lt_size.mpr (by omega)
  have hl := wide hb he
  refine ⟨p,by omega,q,by omega,pr,qr,n,u,rfl,hn₂,
    Lift.transfer (Nat.ModEq.sub_right (by omega : 1 ≤ n) (by omega) hn₁) h₁,
    Lift.transfer (hn₁.add_right 1) h₂,he,?_,hl,?_,paidOver hb hl⟩
  · intro B _
    rw [Bool.eq_false_iff]
    exact fun ht => composite pr.one_lt qr.one_lt (show n=p*q from rfl) ((all B n).mp ht)
  intro i hi
  have hs : 4 < u.size := Nat.lt_size.mpr (by omega)
  have hspan : (span 2 u)^2 ≤ u := by
    rw [span,← pow_mul]
    exact Nat.lt_size.mp (by omega)
  have hd : 4*(3*(i+1))+1 < q := by
    have hv := (ceil 2 u (by decide : 0<3)).2
    have heq : p*q+1=4*u := he
    have hq₂ : (4*span 2 u)^2 < q^2 := by
      nlinarith only [hspan,heq,Nat.mul_le_mul_right q hq,Nat.le_of_lt qr.pos,qr.two_le]
    have : 4*span 2 u < q := lt_of_not_ge fun ht => hq₂.not_ge (Nat.pow_le_pow_left ht 2)
    omega
  rw [proper,decide_eq_false_iff_not]
  rintro ⟨hd₀,_,hd₁⟩
  have cop := qr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hd)
  have hv := cop.symm.dvd_of_dvd_mul_right (show 4*(3*(i+1))+1 ∣ p*q from hd₁)
  rcases (Nat.dvd_prime pr).mp hv with ht|ht <;> omega

end BitRace.PlusTrace.Cross
