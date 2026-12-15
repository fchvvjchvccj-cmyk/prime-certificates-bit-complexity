import tools.e3.GrowGap

/-! 同时指定最小素因子、低阶障碍和轮模数。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing

open DeepHalf
variable {n p m a d t r b x M L : ℕ}

structure Seed (p m : ℕ) : Prop where
  prime : p.Prime
  big : 131072 ≤ p
  pos : 0 < m
  next : (m+1).Prime
  lt : m+1 < p
  huge : 1024^(12*m) < p
  small : ∀ a : ℕ, 0 < a → a ≤ 1024 → a ∣ m
  three : Nat.Coprime 3 (p-1)
  unit : (m+1).Coprime (p-1)

theorem seed (hx : 0 < x) (b : ℕ) : ∃ p m, Seed p m ∧ x ∣ m ∧ b < p := by
  let w := x*Nat.factorial 1024
  have hw := Nat.mul_pos hx (Nat.factorial_pos 1024)
  obtain ⟨r,hr,lt,one⟩ := Nat.exists_prime_gt_modEq_one (k:=w) 3 hw.ne'
  let m := r-1
  have eq : m+1=r := by unfold m;omega
  have dw : w ∣ m := Nat.modEq_iff_dvd' (by omega : 1 ≤ r) |>.mp one.symm
  have odd : Odd r := hr.odd_of_ne_two (by omega)
  obtain ⟨p,gt,hp,h⟩ := Nat.forall_exists_prime_gt_and_modEq
    (1024^(12*m)+r+b+131072) (by positivity : 3*r ≠ 0)
    (Nat.coprime_two_left.mpr ((by decide : Odd 3).mul odd))
  have nn : 0 ≤ (1024:ℕ)^(12*m) := Nat.zero_le _
  have he := h.sub (by omega : 1 ≤ p) (by decide : 1 ≤ 2) (Nat.ModEq.refl 1)
  have cp : (3*r).Coprime (p-1) :=
    (show (p-1).Coprime (3*r) from he.gcd_eq.trans (Nat.coprime_one_left _)).symm
  refine ⟨p,m,⟨hp,by omega,by omega,eq.symm ▸ hr,by omega,by omega,?_,
    Nat.Coprime.of_dvd_left (dvd_mul_right _ _) cp,?_⟩,(dvd_mul_right _ _).trans dw,by omega⟩
  · exact fun _ lo hi => (Nat.dvd_factorial lo hi).trans ((dvd_mul_left _ _).trans dw)
  · rw [eq];exact Nat.Coprime.of_dvd_left (dvd_mul_left _ _) cp

theorem initial (s : Seed p m) (t : ℕ) :
    ∃ u : ℕ, 0 < u ∧ u < p*(p-1) ∧
      p ∣ 3^(2*t)*(m*(m+1))*u+1 ∧ 3^(2*t)*(m*(m+1))*u ≡ m [MOD p-1] := by
  have big := s.big
  have lt := s.lt
  have pos := s.pos
  have low : ∀ k, 0 < k → k < p → k.Coprime p := fun _ a b =>
    (s.prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt a b)).symm
  have c := ((low 3 (by decide) (by omega)).pow_left (2*t)).mul_left
    ((low m pos (by omega)).mul_left (low (m+1) (by omega) lt))
  have cp := low (p-1) (by omega) (by omega)
  obtain ⟨y,hy⟩ := solve c (by omega) (p-1)
  obtain ⟨z,hz⟩ := solve ((s.three.pow_left (2*t)).mul_left s.unit) (by omega) 1
  obtain ⟨u,hu,he⟩ := Nat.chineseRemainder cp.symm y z
  let v := u%(p*(p-1))
  have hv := Nat.mod_modEq u (p*(p-1))
  have ha := (((hv.of_dvd (dvd_mul_right _ _)).trans hu).mul_right _).trans hy
  have ha' := ha.add_right 1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p),mul_comm (u%_)] at ha'
  have dv := (ha'.dvd_iff dvd_rfl).mpr dvd_rfl
  have nz : 0 < v := by
    by_contra! h
    change p ∣ _*v+1 at dv
    rw [show v=0 by omega,mul_zero,zero_add] at dv
    have := Nat.dvd_one.mp dv
    omega
  refine ⟨v,nz,Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)),dv,?_⟩
  have hz' := (((hv.of_dvd (dvd_mul_left _ _)).trans he).mul_right _).trans hz
  change 3^(2*t)*(m*(m+1))*v ≡ m [MOD p-1]
  rw [show 3^(2*t)*(m*(m+1))*v=v*(3^(2*t)*(m+1))*m by ring]
  simpa only [one_mul] using hz'.mul_right m

end BitRace.Replay.Composite.DuoStop.Growing
