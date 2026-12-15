import RaceSquareFour

/-! 判素只需检查有限个系数表。这里统一处理有符号表。 -/
namespace BitRace.Square

def Clean (n M : ℕ) : Prop :=
  ∀ w b c h d : ℤ, 0<d → d*((M:ℤ)-1)^4 ≤ 2*n →
    |w|≤4*d → |b|≤8*d → |c|≤8*d → |h|≤4*d →
    (n:ℤ)=w+b*M+c*(M:ℤ)^2+h*(M:ℤ)^3+d*(M:ℤ)^4 →
    ¬ test n M w c h d

theorem bounds {s a z t u L : ℤ} (tp : 1≤t) (up : 1≤u) (lp : 1≤L)
    (sg : |s|≤1) (zp : |z|≤L) (ap : |a|≤2*L) :
    let C := t*u
    let H := u+s*t+2*C*z
    let d := C*L^2
    |(1+t*z)*(s+u*z)|≤4*d ∧ |a*H|≤8*d ∧
      |L*H+C*a^2|≤8*d ∧ |2*C*a*L|≤4*d := by
  intro C H d
  have pt : 0<t := by omega
  have pu : 0<u := by omega
  have pl : 0<L := by omega
  have pc : 0<C := mul_pos pt pu
  have ta : t≤C := by unfold C;nlinarith
  have ua : u≤C := by unfold C;nlinarith
  have tau := le_mul_of_one_le_right pc.le lp
  have hh : |H|≤4*C*L := by
    refine (abs_add_le ..).trans ?_
    have a1 := abs_add_le u (s*t)
    rw [abs_of_pos pu,abs_mul,abs_of_pos pt] at a1
    rw [abs_mul (2*C),abs_of_pos (by positivity : 0<2*C)]
    nlinarith
  have zt : |1+t*z|≤2*t*L := by
    refine (abs_add_le ..).trans ?_
    rw [abs_one,abs_mul,abs_of_pos pt];nlinarith
  have zu : |s+u*z|≤2*u*L := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos pu];nlinarith
  refine ⟨?_,?_,?_,?_⟩
  · rw [abs_mul]
    have j := mul_le_mul zt zu (abs_nonneg _) (by positivity)
    exact j.trans (by unfold d C;exact le_of_eq (by ring))
  · rw [abs_mul]
    exact (mul_le_mul ap hh (abs_nonneg _) (by positivity)).trans (by unfold d;exact le_of_eq (by ring))
  · refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos pl,abs_of_nonneg (by positivity : 0≤C*a^2)]
    have cc : a^2≤(2*L)^2 := by rw [←sq_abs a];gcongr
    have e := mul_le_mul_of_nonneg_left cc pc.le
    have j := mul_le_mul_of_nonneg_left hh pl.le
    unfold d at *
    linarith
  · rw [abs_mul,abs_mul,abs_of_pos pl,abs_of_pos (by positivity : 0<2*C)]
    unfold d
    calc
      _ ≤ 2*C*(2*L)*L := by gcongr
      _ = _ := by ring

theorem ceiling {n x y t u L F M : ℕ} {s : ℤ}
    (eq : n=x*y) (up : 0<u) (mp : 3≤M) (lp : 0<L)
    (lo : L*(M-1)^2≤F) (ex : x=1+t*F) (ey : (y:ℤ)=s+u*F) (sg : -1 ≤ s) :
    (t:ℤ)*u*L^2*((M:ℤ)-1)^4≤2*n := by
  have ma : 4≤(M-1)^2 := by nlinarith [show 2≤M-1 by omega]
  have fp : 4≤F := by nlinarith
  have h : u*F≤2*y := by
    have e : (u:ℤ)*F ≥ 4 := by exact_mod_cast (by nlinarith : u*F≥4)
    apply Int.ofNat_le.mp;push_cast;linarith
  have b : t*F*(u*F)≤x*(2*y) := Nat.mul_le_mul (by omega) h
  have r : t*u*L^2*(M-1)^4≤2*n := calc
    _ = t*u*(L*(M-1)^2)^2 := by ring
    _ ≤ t*u*F^2 := by gcongr
    _ = t*F*(u*F) := by ring
    _ ≤ x*(2*y) := b
    _ = _ := by rw [eq];ring
  have j := Int.ofNat_le.mpr r
  push_cast [Nat.cast_sub (by omega : 1≤M)] at j
  exact j

end BitRace.Square
