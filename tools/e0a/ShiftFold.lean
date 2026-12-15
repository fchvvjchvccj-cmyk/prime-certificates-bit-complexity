import ShiftGate
namespace BitRace.Shift

theorem rounding {i j k a b c : ℕ}
    (h : i≤a*k) (u : a*k < i+k) (f : j≤b*k) (v : b*k < j+k)
    (g : i+j≤c*k) (w : c*k < i+j+k) :
    ∃ d : ℕ, d≤1 ∧ 2^a*2^b=2^d*2^c := by
  have lo : c≤a+b := by
    by_contra! no
    have q := Nat.mul_le_mul_right k (show a+b+1≤c by omega)
    rw [add_mul,add_mul] at q
    omega
  have hi : a+b≤c+1 := by
    by_contra! no
    have q := Nat.mul_le_mul_right k (show c+2≤a+b by omega)
    rw [add_mul,add_mul] at q
    omega
  exact ⟨a+b-c,by omega,by rw [←pow_add,←pow_add,show a+b-c+c=a+b by omega]⟩

theorem fold {R : Type*} [CommRing R] (z v : R) (h : (3*z)^4+1=(3*z)^2) :
    729*z^4*v=81*z^2*v-9*v ∧ 729*z^6*v= -v := by
  constructor
  · linear_combination 9*v*h
  · linear_combination v*((3*z)^2+1)*h

theorem triple {N W B U S Z V : ℤ}
    (bound : 2*W+2≤B) (p : 0<V) (s : 0≤S)
    (u : U=V^2) (h : S*(B-1)≤U) (e : N=81*U-9*V+1)
    (l : -W*S≤Z) (r : Z≤81*U-1+W*S) :
    -N<Z ∧ Z<2*N ∧ Z/N ∈ ([-1,0,1] : List ℤ) := by
  have su : 2*(W*S)≤U := by nlinarith
  have uv : V≤U := by nlinarith
  rw [neg_mul] at l
  have lt : -N<Z := by omega
  have gt : Z<2*N := by omega
  have np : 0<N := by omega
  have d := Int.ediv_nonneg (show 0≤Z+N by omega) np.le
  rw [Int.add_ediv_of_dvd_right (dvd_refl N),Int.ediv_self np.ne'] at d
  have dl : Z/N<2 := (Int.ediv_lt_iff_lt_mul np).mpr gt
  simp
  omega

theorem transition {W D x t c : ℤ} (w : 12≤W) (d : 2*W+2≤D) (l : -W≤x)
    (u : x<D+W) (b : |t|≤9) (a : |c|≤1) : |(x+t+c)/D|≤1 := by
  rw [abs_le] at b a ⊢
  have pos : 0<D := by omega
  rw [Int.le_ediv_iff_mul_le pos]
  have lt : (x+t+c)/D<2 := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
  omega

theorem combine {J q v : ℤ} (p : 1000≤J) (h : |q|≤J+25) (l : |v|≤25+J/81) :
    |q+9*v|≤2*J := by rw [abs_le] at h l ⊢;omega

theorem height {x d a h : ℕ} (s : 0<h) (b : x*h≤a*d^2+h*(h+1)) :
    x≤a*d^2/h+h+1 := by
  rw [add_assoc,←Nat.sub_le_iff_le_add,Nat.le_div_iff_mul_le s]
  rw [Nat.sub_mul];rw [mul_comm h] at b;omega

end BitRace.Shift
