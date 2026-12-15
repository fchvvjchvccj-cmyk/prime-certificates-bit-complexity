import StarJump

/-! 从同一正方向的两个整数因子出发，下降到四个小进位，再用局部余数封口。 -/
namespace BitRace.Star

theorem tiny {a H k : ℤ} (eq : form k a H=1-k) (odd : H%2=1)
    (five : H%5=3) (mod4 : k%4=2) (small : |k|<10) : False := by
  have z : (a+k/2*H)^2=((k/2)^2+1)*H^2+1-k := by
    have u : k=2*(k/2) := by omega
    unfold form at eq
    linear_combination eq-a*H*u
  generalize a+k/2*H=x at z
  have q5 : ∀ x : ZMod 5, x^2≠2 := by decide
  have q8 : ∀ x : ZMod 8, x^2≠5 := by decide
  have m : ((H:ZMod 5))=3 := by
    have e : H=5*(H/5)+3 := by omega
    exact (show ((H:ℤ):ZMod 5)=3 from by
      conv => lhs;rw [e]
      push_cast
      have e5 : (5:ZMod 5)=0 := by decide
      rw [e5,zero_mul,zero_add])
  have n : (H:ZMod 8)^2=1 := by
    have ex : H=8*(H/8)+H%8 := by omega
    conv => lhs;arg 1;rw [ex]
    have e8 : (8:ZMod 8)=0 := by decide
    rcases show H%8=1 ∨ H%8=3 ∨ H%8=5 ∨ H%8=7 by omega with h|h|h|h <;>
      rw [h] <;> push_cast <;> rw [e8,zero_mul,zero_add] <;> decide
  rw [abs_lt] at small
  rcases show k=2 ∨ k= -2 ∨ k=6 ∨ k= -6 by omega with rfl|rfl|rfl|rfl
  · norm_num at z
    apply q5 x
    rw [←Int.cast_pow,z];push_cast;rw [m];decide
  · norm_num at z
    apply q8 x
    rw [←Int.cast_pow,z];push_cast;rw [n];decide
  · norm_num at z
    apply q8 x
    rw [←Int.cast_pow,z];push_cast;rw [n];decide
  · norm_num at z
    apply q5 x
    rw [←Int.cast_pow,z];push_cast;rw [m];decide

theorem same {h : ℕ} (hp : h.Prime) {a b k : ℤ}
    (odd : (h:ℤ)%2=1) (five : (h:ℤ)%5=3)
    (ap : 2≤a) (bp : 2≤b) (ae : a%2=0) (be : b%2=0)
    (diff : b-a=k*h) (prod : a*b=(h:ℤ)^2+1-k) : False := by
  have H : 2≤(h:ℤ) := by exact_mod_cast hp.two_le
  have co : IsCoprime a (h:ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    rw [Int.natAbs_natCast]
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    have da : (h:ℤ) ∣ a := by
      have e : (h:ℤ) ∣ (a.natAbs:ℤ) := by exact_mod_cast d
      rwa [Int.natCast_natAbs,abs_of_pos (by omega)] at e
    have db : (h:ℤ) ∣ b := by
      rw [show b=k*h+a by omega];exact dvd_add (dvd_mul_left _ _) da
    have u := Int.le_of_dvd (by omega : 0<a) da
    have v := Int.le_of_dvd (by omega : 0<b) db
    have la : (h:ℤ)+1≤a := by omega
    have lb : (h:ℤ)+1≤b := by omega
    have l : -a≤k := by
      by_contra! no
      nlinarith [mul_le_mul_of_nonneg_right no.le (show 0≤(h:ℤ) by omega)]
    nlinarith
  have ek : k%4=2 := by
    have a2 : a=2*(a/2) := by omega
    have b2 : b=2*(b/2) := by omega
    have ab : a*b=4*((a/2)*(b/2)) := by linear_combination b*a2+2*(a/2)*b2
    have he : (h:ℤ)=2*((h:ℤ)/2)+1 := by omega
    have hh : (h:ℤ)^2=4*(((h:ℤ)/2)^2+(h:ℤ)/2)+1 := by
      linear_combination ((h:ℤ)+2*((h:ℤ)/2)+1)*he
    omega
  have val : form k a h=1-k := by
    unfold form
    linear_combination prod-a*diff
  by_cases large : 10 ≤ |k|
  · rcases le_total |a| |(h:ℤ)| with l|l
    · exact descend large (by omega) (congrArg abs val) (abs_pos.mpr (by omega)) l co
    · apply descend (x:= -(h:ℤ)) (y:=a) large (by omega)
      · rw [turn,val,abs_neg]
      · exact abs_pos.mpr (by omega)
      · rwa [abs_neg]
      · obtain ⟨u,v,w⟩ := co
        exact ⟨-v,u,by linear_combination w⟩
  exact tiny val odd five ek (by omega)

end BitRace.Star
