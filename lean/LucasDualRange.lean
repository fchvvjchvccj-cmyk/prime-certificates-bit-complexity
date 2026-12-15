import LucasDualCRT

/-! 实际折回项的逐项界以及接续时的统一系数范围。 -/
namespace LucasDual
variable {B v u w c p a b x y : ℤ}

theorem conv {ι : Type} (s : Finset ι) (f : ι → ℤ)
    (size : 2*(s.card:ℤ)≤5*p) (h : ∀ i ∈ s, |f i|≤6*(32*B)^2)
    (sub : |x|≤32*B) : |∑ i ∈ s, f i - x| ≤ 15360*p*B^2+32*B := by
  have l : |∑ i ∈ s, f i| ≤ ∑ _i ∈ s, 6*(32*B)^2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)
  rw [Finset.sum_const,nsmul_eq_mul] at l
  apply (abs_sub _ _).trans
  nlinarith [mul_le_mul_of_nonneg_right size (sq_nonneg B)]

theorem overflow (hp : 1≤p) (hb : 6≤B) (hu : 0≤u ∧ u<B-1) (hw : 0≤w ∧ w<B+1)
    (h : |v|≤15360*p*B^2+32*B) (e : v=mix B u w c) :
    |c|≤16384*p := by
  have pos : 0<B^2-1 := by nlinarith
  have a : |(B+1)*u| ≤ B^2-1 := by rw [abs_le];constructor <;> nlinarith
  have b : |(1-B)*w| ≤ B^2-1 := by rw [abs_le];constructor <;> nlinarith
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [←abs_of_pos pos,←abs_mul,show (B^2-1)*c=v-((B+1)*u+(1-B)*w) by
      unfold mix at e;linear_combination -e,abs_of_pos pos]
  apply (abs_sub ..).trans
  have ub := abs_add_le ((B+1)*u) ((1-B)*w)
  have s := mul_le_mul_of_nonneg_left hp (by nlinarith : 0≤1024*B^2-16384)
  nlinarith

theorem shiftPair (ha : |a|≤6) (hx : |x|≤B)
    (hb' : |b|≤6) (hy : |y|≤B) : |a*x-b*y|≤12*B := by
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul]
  have u := mul_le_mul ha hx (abs_nonneg _) (by decide)
  have v := mul_le_mul hb' hy (abs_nonneg _) (by decide)
  omega

theorem closed (_hp : 1≤p) (big : 262144*p≤B)
    (hu : 0≤u ∧ u<B-1) (hw : 0≤w ∧ w<B+1) (hc : |c|≤16384*p)
    (ha : |a|≤12*B) (hb : |b|≤144*(16384*p)) :
    |u+w+a+b-c|≤24*B := by
  rw [abs_le] at ha hb hc ⊢
  omega

theorem closed32 (hp : 1≤p) (big : 1048576*p≤B)
    (hu : 0≤u ∧ u<B-1) (hw : 0≤w ∧ w<B+1) (hc : |c|≤16384*p)
    (ha : |a|≤12*B) (hb : |b|≤144*(16384*p)) :
    |u+w+a+b-c|≤32*B := by
  have h := closed hp (by omega : 262144*p≤B) hu hw hc ha hb
  omega

end LucasDual
