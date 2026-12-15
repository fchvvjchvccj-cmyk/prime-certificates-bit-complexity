import LucasSplitCount

/-! 六进非等宽列的负向折叠，逐槽权重和欧氏末商。 -/
namespace LucasSplit

theorem fold {K : Type} [CommRing K] (h : K) (e : h^4=1-h^2)
    (a b c d f g x y : K) :
    a+b*h+c*h^2+d*h^3+f*h^4+g*h^5+x*h^6+y*h^7 =
    (a+f-x)+(b+g-y)*h+(c-f+2*x)*h^2+(d-g+2*y)*h^3 := by
  linear_combination (f+g*h+x*(h^2-1)+y*(h^3-h))*e

theorem ceiling (i j k : ℕ) (h : 0<k) :
    let w := fun i => (i+k-1)/k
    w (i+j) ≤ w i+w j ∧ w i+w j ≤ w (i+j)+1 := by
  dsimp
  have l (x : ℕ) : x ≤ ((x+k-1)/k)*k ∧ ((x+k-1)/k)*k < x+k := by
    have a := Nat.div_mul_le_self (x+k-1) k
    have b := Nat.lt_mul_div_succ (x+k-1) h
    rw [mul_add,mul_one,mul_comm k] at b
    omega
  obtain ⟨a,b⟩ := l i
  obtain ⟨c,d⟩ := l j
  obtain ⟨e,f⟩ := l (i+j)
  constructor <;> apply Nat.lt_succ_iff.mp <;> apply (Nat.mul_lt_mul_right h).mp <;>
    simp only [Nat.succ_mul,add_mul,one_mul] <;> omega

def pairs (p i : ℕ) := min (i+1) (2*p-1-i)
def mass (p u : ℕ) := if u < p/2 then
    pairs p u+pairs p (u+p)+pairs p (u+p+p/2)
  else pairs p u+pairs p (u+p/2)+2*pairs p (u+p)

theorem weights {p u : ℕ} (hp : 4 ∣ p) (hu : u<p) :
    mass p u=if u<p/2 then 3*p/2-1-u else 7*p/2-2-2*u := by
  unfold mass pairs
  split <;> omega

theorem mid {p : ℕ} (hp : 4 ∣ p) (lo : 4≤p) :
    mass p (p/2-1)+mass p (p-1)=5*p/2 := by
  rw [weights hp (by omega),weights hp (by omega)]
  split_ifs <;> omega

theorem euclidean {x b r : ℤ} (hb : 0<b) (h : |x|≤r*b) :
    |x/b|≤r := by
  rw [abs_le] at h ⊢
  exact ⟨(Int.le_ediv_iff_mul_le hb).mpr (by rw [neg_mul]; exact h.1),
    (Int.ediv_le_of_le_mul hb h.2)⟩

theorem carry {p t i j l m : ℤ} (hp : 4≤p) (ht : 6≤t) (h : 2*(l+m)≤5*p)
    (a : |i|≤(18*l+2)*t) (b : |j|≤(18*m+2)*t) :
    |i-j|≤46*p*t := by
  calc
    _ ≤ |i|+|j| := abs_sub _ _
    _ ≤ (18*l+2)*t+(18*m+2)*t := add_le_add a b
    _ ≤ _ := by rw [←add_mul];exact mul_le_mul_of_nonneg_right (by omega) (by omega)

theorem step {r c b x : ℤ} (pos : 0≤r) (small : r<b) (cap : |c|≤x)
    (h : 2*x+2≤b) : 2*|r+c|≤3*b ∧ 2*|r+c-3|≤3*b := by
  rw [abs_le] at cap
  simp only [abs_eq_max_neg]
  omega

end LucasSplit
