import tools.e3.Balanced
import RaceCrossBarrier

/-! 把第五轮的跨侧第一段与实际到达路径放在同一个整数上。 -/
namespace BitRace.Replay.Composite.Semiprime

open BitRace.PlusTrace BitRace.PlusTrace.Band LiveReuse
open Classical Finset
noncomputable section

variable {m p q n r : ℕ}

theorem second (hm : Nat.Coprime 72 m) (hp : p%72 = 43)
    (cop : (p-1).Coprime (m*7)) (L : ℕ) :
    ∃ q > L, q.Prime ∧ q ≡ 1 [MOD 72*m] ∧ q ≡ 7 [MOD p-1] := by
  let u := (p-1)/6
  have he : p-1 = 6*u := by unfold u; omega
  have hu : 0 < u := by omega
  have hd : u ∣ p-1 := by rw [he]; exact dvd_mul_left _ _
  have h12 : u.Coprime 12 := by
    have hc : u ≡ 7 [MOD 12] := by rw [Nat.ModEq]; omega
    exact Lift.transfer hc (by decide)
  have hc := Nat.coprime_mul_iff_right.mp cop
  have hv := h12.mul_right (Nat.Coprime.of_dvd_left hd hc.1)
  obtain ⟨t,ht,hs⟩ := Nat.chineseRemainder hv 1 0
  let a := 6*t+1
  have h₁ : a ≡ 7 [MOD p-1] := by
    rw [he]
    exact (ht.mul_left' 6).add_right 1
  have h₂ : a ≡ 1 [MOD 72*m] := by
    rw [show 72*m=6*(12*m) by ring]
    exact (hs.mul_left' 6).add_right 1
  have ha := (Lift.transfer h₁ hc.2.symm).mul_right
    (Lift.transfer h₂ (Nat.coprime_one_left _))
  have hmp : 0 < m := Nat.pos_of_ne_zero (fun he => by rw [he] at hm; revert hm; decide)
  obtain ⟨q,hq,hpr,hr⟩ := Nat.forall_exists_prime_gt_and_modEq L
    (show (p-1)*(72*m) ≠ 0 by
      have : 0 < p-1 := by omega
      positivity) ha
  exact ⟨q,hq,hpr,(hr.of_dvd (dvd_mul_left _ _)).trans h₂,
    (hr.of_dvd (dvd_mul_right _ _)).trans h₁⟩

structure Both (m r n p q : ℕ) : Prop where
  side : Side m n q p
  ratio : 16*p+16 < q
  residue : n%72 = 43
  unit : n.Coprime r
  before : (n-1).Coprime r
  after : (n+1).Coprime r
  smaller : p.Prime
  congr : q ≡ 7 [MOD p-1]
  lower : 8190 < p
  first : p%72 = 43

theorem both (m r b L : ℕ) (hm : 131072 ≤ m) (hr : Nat.Coprime 72 r) :
    ∃ n p q, b < n.size ∧ L < p ∧ Both m r n p q := by
  have h₀ : 0 < r := Nat.pos_of_ne_zero fun h => by rw [h] at hr; revert hr; decide
  obtain ⟨p,hp,pr,h,ha,hb⟩ := Cross.avoid (L+r+8190) (r*7) (hr.mul_right (by decide))
  obtain ⟨q,hq,qr,hh,hc⟩ := second hr h ha (16*p+16+2^(m+b))
  have hq' : 16*p+16 < q := (Nat.le_add_right _ _).trans_lt hq
  let n := p*q
  have hn : n ≡ p [MOD 72*r] := by simpa [n] using hh.mul_left p
  have h₁ : n ≡ p [MOD r] := hn.of_dvd (dvd_mul_left _ _)
  have h₂ : n%72=43 := (show n%72=p%72 from hn.of_dvd (dvd_mul_right _ _)).trans h
  have hl : m+b < n.size := Nat.lt_size.mpr
    (le_trans (by omega : 2^(m+b) ≤ q) (Nat.le_mul_of_pos_left q pr.pos))
  have hf : n.Coprime r := Nat.coprime_mul_iff_left.mpr
    ⟨pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h₀ (by omega)),
      qr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h₀ (by omega))⟩
  refine ⟨n,p,q,by omega,by omega,?_,by omega,h₂,hf,?_,?_,pr,hc,by omega,h⟩
  · exact ⟨hm,by omega,Nat.odd_iff.mpr (by omega),mul_comm p q,qr,pr.one_lt,by omega⟩
  · exact Lift.transfer (Nat.ModEq.sub_right (by omega : 1 ≤ n) (by omega) h₁)
      (Nat.coprime_mul_iff_right.mp ha).1
  · exact Lift.transfer (h₁.add_right 1) (Nat.coprime_mul_iff_right.mp hb).1

theorem Both.six (h : Both m r n p q) : Nat.gcd (q-1) (p-1) ∣ 6 := by
  have := h.ratio
  have hd := (Nat.modEq_iff_dvd' (by omega : 7 ≤ q)).mp h.congr.symm
  have ht := Nat.dvd_sub (Nat.gcd_dvd_left (q-1) (p-1)) ((Nat.gcd_dvd_right _ _).trans hd)
  rwa [show q-1-(q-7) = 6 by omega] at ht

theorem Both.live (h : Both m r n p q) {z : Bits}
    (live : Dispatch.reached 16384 m n z) : Bad m n z := by
  by_contra no
  have hn : 1 < n := by have := h.residue; omega
  have hu : value n z ^ (n-1) ≡ 1 [MOD n] := by
    rw [Nat.ModEq,Nat.mod_eq_of_lt hn]
    by_contra! he
    exact no (by_factor h.side.start live (dvd_refl n) hn he)
  have pow (t : ℕ) (ht : value n z ^ (Nat.gcd (q-1) (p-1)) ≡ 1 [MOD t]) :
      value n z ^ 12 ≡ 1 [MOD t] := by
    obtain ⟨k,hk⟩ := h.six.trans (by decide : 6 ∣ 12)
    rw [hk,pow_mul]
    simpa using ht.pow k
  have hq := pow q (force h.side.prime h.smaller.one_lt h.side.eq hu)
  have hp := force h.smaller h.side.prime.one_lt (h.side.eq.trans (mul_comm q p)) hu
  rw [Nat.gcd_comm] at hp
  have hc := (Nat.coprime_primes h.side.prime h.smaller).mpr (by have := h.ratio; omega)
  have hall : value n z ^ 12 ≡ 1 [MOD n] := by
    have ha := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hq,pow p hp⟩
    rwa [← h.side.eq] at ha
  have hit : Frame.reject 16384 n (Marked.base z) = true := by
    apply decide_eq_true
    change value n z ^ 12 * Marked.base z ≡ Marked.base z [MOD n]
    simpa only [one_mul] using hall.mul_right (Marked.base z)
  exact Bool.false_ne_true (live.2.2.2.symm.trans hit)

/-- 沿用 RaceCrossBarrier.lateComposite 的候选上界，但增加第二个素数的同余约束。 -/
theorem Both.miss (h : Both m r n p q) {u : ℕ} (he : n+1 = 4*u) :
    ∀ i < Cross.width 2 u 3 - 1, proper n (4*(3*(i+1))+1) = false := by
  have hn := h.residue
  have hn' := h.side.eq.trans (mul_comm q p)
  have hq := h.ratio
  have hp := h.lower
  have lo := Nat.le_mul_of_pos_right p h.side.prime.pos
  have rem : p%12 = 7 := by have := h.first; omega
  intro i hi
  have hs : 4 < u.size := Nat.lt_size.mpr (by omega)
  have hspan : (span 2 u)^2 ≤ u := by
    rw [span,← pow_mul]
    exact Nat.lt_size.mp (by omega)
  have hd : 4*(3*(i+1))+1 < q := by
    have hv := (Cross.ceil 2 u (by decide : 0<3)).2
    have heq : p*q+1=4*u := by omega
    have hq₂ : (4*span 2 u)^2 < q^2 := by
      nlinarith only [hspan,heq,Nat.mul_le_mul_right q hq,Nat.le_of_lt h.side.prime.pos,
        h.side.prime.two_le]
    have : 4*span 2 u < q := lt_of_not_ge fun ht => hq₂.not_ge (Nat.pow_le_pow_left ht 2)
    omega
  rw [proper,decide_eq_false_iff_not]
  rintro ⟨hd₀,_,hd₁⟩
  have cop := h.side.prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hd)
  have hv := cop.symm.dvd_of_dvd_mul_right (show 4*(3*(i+1))+1 ∣ p*q from hn' ▸ hd₁)
  rcases (Nat.dvd_prime h.smaller).mp hv with ht|ht <;> omega

theorem Both.joint (h : Both m r n p q) (B : ℕ) (hb : 1 ≤ B) :
    let u := (n+1)/4
    let H := Cross.width 2 u 3
    Cross.test B n = (!Cross.Free.sieve n 4 u H) ∧ Cross.test B n = false ∧
      n.size^2 < H ∧ (∀ i < H-1, proper n (4*(3*(i+1))+1) = false) ∧
      (∀ T, (Fin (H-1) ↪ Fin T) → CM.V n.size < T ∧ CM.U n.size < T) ∧
      (stopped m n).card ≤ 12 ∧
      ∀ z, Dispatch.reached 16384 m n z → Bad m n z ∧
        ∀ auth l, LiftReuse.test auth n (value n z) l = ⟨false,[(n-1)/6],[],none⟩ := by
  have hr := h.residue
  have hn : 64 < n.size := by have := h.side.start; have := h.side.big; omega
  have he : n+1=4*((n+1)/4) := by omega
  have hl := Cross.wide hn he
  have bad : ¬ n.Prime := by
    rw [h.side.eq]
    exact Nat.not_prime_mul h.side.prime.ne_one h.smaller.ne_one
  refine ⟨Cross.actual hr hb,?_,hl,h.miss he,Cross.paidOver hn hl,h.side.twelve,?_⟩
  · exact Bool.eq_false_iff.mpr (fun ok => bad ((Cross.all B n).mp ok))
  · intro z live
    exact ⟨h.live live,LiftReuse.failed h.side.start (h.live live) (by omega)⟩

end
end BitRace.Replay.Composite.Semiprime
