import LucasDeltaSample

/-! 用末端商的余数省去部分七阶。只需给出一个正向真因子。 -/
namespace LucasDeltaWindow
variable {n L H c x y : ℕ}

theorem short (big : 1<L) (shape : n+1=L*(H*L+c))
    (lo : H*L+c+6 < (6*L+1)*c) (hi : H*L+c+c*(L-1) < L*(L-1))
    (xy : n=x*y) (hx : 1<x) (dir : x ≡ 1 [MOD 6*L]) : False := by
  obtain ⟨r,er⟩ := (Nat.modEq_iff_dvd' hx.le).mp dir.symm
  have dy : L ∣ y+1 := by
    have a : L ∣ n+1 := ⟨_,shape⟩
    have b : L ∣ (x-1)*y := by
      rw [er]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
    convert Nat.dvd_sub a b using 1
    rw [Nat.sub_mul,one_mul,xy];have : y≤x*y := by nlinarith
    omega
  obtain ⟨v,ev⟩ := dy
  have hr : 0<r := by by_contra! h;rw [show r=0 by omega,mul_zero] at er;omega
  have hv : 0<v := by by_contra! h;rw [show v=0 by omega,mul_zero] at ev;omega
  have eq : H*L+c+6*r=6*L*r*v+v := by
    have ex : x=6*L*r+1 := by omega
    apply Nat.eq_of_mul_eq_mul_left (show 0<L by omega)
    rw [mul_add,←shape,xy,ex]
    nlinarith only [congrArg (fun z : ℕ => (6*L*r+1)*z) ev]
  have vc : v<c := by
    have a : 1 ≤ L*v := Nat.mul_pos (by omega) hv
    have b := Nat.mul_le_mul_left (r-1) a
    rw [Nat.mul_one,Nat.sub_mul,one_mul] at b
    have f : r-1+L*v ≤ r*(L*v) := by
      have := Nat.le_mul_of_pos_left (L*v) hr
      omega
    by_contra! h
    nlinarith only [f,eq,lo,Nat.sub_add_cancel hr,Nat.mul_le_mul_left (6*L+1) h]
  have rc : c+6*r<L := by
    apply (Nat.mul_lt_mul_right (show 0<L-1 by omega)).mp
    have z : 6*r*(L-1) ≤ H*L+c := by
      rw [Nat.mul_sub,Nat.mul_one]
      have h : 6*r*L ≤ 6*L*r*v := by nlinarith [Nat.le_mul_of_pos_right (6*L*r) hv]
      omega
    rw [add_mul];omega
  by_cases h : 6*r*v≤H
  · nlinarith only [eq,vc,Nat.zero_le r,Nat.mul_le_mul_right L h]
  · have g : H+1≤6*r*v := by omega
    nlinarith only [eq,rc,Nat.zero_le v,Nat.mul_le_mul_right L g]
end LucasDeltaWindow
