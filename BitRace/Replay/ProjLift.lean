import BitRace.DegreeRace

/-! Pigeonhole in projective coordinates. The coefficient
used as denominator is checked modulo p, so a nonzero integer
alone cannot impersonate a nonzero field element. -/
namespace BitRace.PowerClass.Degree.Projective
variable {p k H : ℕ} [Fact p.Prime]

def bits (p k : ℕ) := (p.size*k+k)/(k+1)

omit [Fact p.Prime] in
theorem volume (p : ℕ) (pos : 0 < k) :
    p^k < (2^(bits p k))^(k+1) := by
  have bound := Nat.mod_lt (p.size*k+k) (by omega : 0 < k+1)
  have eq := Nat.mod_add_div (p.size*k+k) (k+1)
  have low : p.size*k ≤ bits p k*(k+1) := by
    unfold bits
    rw [mul_comm _ (k+1)]
    omega
  have step := Nat.pow_lt_pow_left (Nat.lt_size_self p) pos.ne'
  rw [← pow_mul] at step ⊢
  exact step.trans_le (Nat.pow_le_pow_right (by decide) low)

abbrev Row (k H : ℕ) := Fin k → Fin H

noncomputable def code (v : Fin k → ZMod p) (x : Fin H × Row k H) (i : Fin k) : ZMod p :=
  (x.2 i).val - (x.1.val:ZMod p)*v i

theorem collide (v : Fin k → ZMod p) (small : H≤p) (many : p^k < H^(k+1)) :
    ∃ a : ℤ, a.natAbs < H ∧ (a:ZMod p) ≠ 0 ∧
      ∀ i, ∃ b : ℤ, b.natAbs < H ∧ (b:ZMod p)=(a:ZMod p)*v i := by
  classical
  have card : Fintype.card (Fin k → ZMod p) < Fintype.card (Fin H × Row k H) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,Fintype.card_fin]
    unfold Row
    rwa [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_succ']
  obtain ⟨x,y,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt (code (H:=H) v) card
  let a : ℤ := (x.1.val:ℤ)-y.1.val
  have eq (i) : ((x.2 i).val:ZMod p)-(y.2 i).val=(a:ZMod p)*v i := by
    have r := congrFun same i
    unfold code at r
    simp only [a,Int.cast_sub,Int.cast_natCast]
    linear_combination r
  have recover (r s : Fin H) (h : (r.val:ZMod p)=s.val) : r=s :=
    Fin.ext (((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt
      (r.isLt.trans_le small) (s.isLt.trans_le small))
  refine ⟨a,by unfold a;omega,?_,?_⟩
  · intro zero
    apply ne
    refine Prod.ext (recover _ _ ?_) (funext fun i => recover _ _ ?_)
    · rwa [show a=(x.1.val:ℤ)-y.1.val from rfl,Int.cast_sub,Int.cast_natCast,
        Int.cast_natCast,sub_eq_zero] at zero
    · have e := eq i
      rwa [zero,zero_mul,sub_eq_zero] at e
  · intro i
    refine ⟨((x.2 i).val:ℤ)-(y.2 i).val,by omega,?_⟩
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,eq]

theorem shrink (v : Fin k → ZMod p) (_positive : 0 < H) (many : p^k < H^(k+1)) :
    ∃ a : ℤ, a.natAbs < H ∧ (a:ZMod p) ≠ 0 ∧
      ∀ i, ∃ b : ℤ, b.natAbs < H ∧ (b:ZMod p)=(a:ZMod p)*v i := by
  rcases le_or_gt H p with l|large
  · exact collide v l many
  have hp : p.Prime := Fact.out
  refine ⟨1,by simpa using (hp.one_lt.trans large),by simp,?_⟩
  intro i
  exact ⟨((v i).val:ℤ),by exact (v i).val_lt.trans large,by rw [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_one,one_mul]⟩

end BitRace.PowerClass.Degree.Projective


/-! A monic factor may be rescaled by a unit to reduce all
of its coefficients, including the leading coefficient. -/
namespace BitRace.PowerClass.Degree.Projective
open Polynomial
variable {n p : ℕ}

def Short (b : ℕ) (P : (ZMod n)[X]) :=
  ∀ i : ℕ, ∃ k : ℤ, k.natAbs < 2^b ∧ (k:ZMod n)=P.coeff i

theorem scale [Fact p.Prime] {P : (ZMod p)[X]} (mon : P.Monic)
    (pos : 0 < P.natDegree) :
    ∃ a : ZMod p, IsUnit a ∧ Short (bits p P.natDegree) (C a*P) := by
  let v (i : Fin P.natDegree) := P.coeff i.val
  obtain ⟨a,ha,unit,small⟩ := shrink v (by positivity) (volume p pos)
  refine ⟨(a:ZMod p),isUnit_iff_ne_zero.mpr unit,?_⟩
  intro i
  rw [coeff_C_mul]
  rcases lt_trichotomy i P.natDegree with low|mid|high
  · exact small ⟨i,low⟩
  · exact ⟨a,ha,by rw [mid,mon.coeff_natDegree,mul_one]⟩
  · exact ⟨0,by simp,by rw [coeff_eq_zero_of_natDegree_lt high,mul_zero,Int.cast_zero]⟩

theorem scale_monic [Nontrivial (ZMod n)] {P : (ZMod n)[X]} (mon : P.Monic)
    {a : ZMod n} (unit : IsUnit a) :
    (C a*P).natDegree=P.natDegree ∧ (C a*P).leadingCoeff=a := by
  have c : (C a*P).coeff P.natDegree=a := by rw [coeff_C_mul,mon.coeff_natDegree,mul_one]
  have eq := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_C_mul_le a P)
    (by rw [c];exact unit.ne_zero)
  exact ⟨eq,by rw [leadingCoeff,eq,c]⟩

end BitRace.PowerClass.Degree.Projective
