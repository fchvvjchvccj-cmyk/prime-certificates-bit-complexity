import ShiftGate
namespace BitRace.Shift
open Plus

theorem reducePath {k d a H : ℕ} (p : Path k d a H) (dp : 0 < d) :
    ∃ x y, H=d*y ∧ Path k 1 x y := by
  suffices h : ∃ x y, a=d*x ∧ H=d*y ∧ Path k 1 x y by
    obtain ⟨x,y,_,s,v⟩ := h
    exact ⟨x,y,s,v⟩
  induction p with
  | base => exact ⟨0,1,by simp,by simp,.base⟩
  | @next a b c p e ih =>
    obtain ⟨x,y,h,j,r⟩ := ih
    obtain ⟨z,w⟩ := (common (Path.next p e)).2
    exact ⟨y,z,j,w,r.next (Nat.eq_of_mul_eq_mul_left dp (by
      rw [mul_add,←h,←w,e,j];ring))⟩

theorem modK {k x y : ℕ} (p : Path k 1 x y) :
    k ∣ y ∨ k ∣ y+1 ∨ k ∣ y-1 := by
  have r : ((x:ZMod k)=0 ∧ (y:ZMod k)=1) ∨ ((x:ZMod k)=1 ∧ (y:ZMod k)=0) ∨
      ((x:ZMod k)=0 ∧ (y:ZMod k)= -1) ∨ ((x:ZMod k)= -1 ∧ (y:ZMod k)=0) := by
    induction p with
    | base => simp
    | @next a b c _ h ih =>
      have j : (c:ZMod k)= -a := by
        rw [eq_neg_iff_add_eq_zero,←Nat.cast_add,add_comm,h,Nat.cast_mul,ZMod.natCast_self,zero_mul]
      rcases ih with t|t|t|t <;> simp [j,t.1,t.2]
  by_cases h : y=0
  · simp [h]
  rw [←ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_zero_iff,
      Nat.cast_add,Nat.cast_sub (by omega : 1≤y),Nat.cast_one]
  rcases r with t|t|t|t <;> simp [t.2]

theorem small {k d a H m r : ℕ} (p : Path k d a H) (s : H=2^(m+4)*3^(r+1))
    (e : d^2=k+1) (l : 3≤k) (dd : d < H) : d=2 ∨ d=3 := by
  have dp : 2≤d := by nlinarith
  obtain ⟨x,y,h,pa⟩ := reducePath p (by omega)
  have yp : 1 < y := by by_contra! no;nlinarith
  have hy : y ∣ H := ⟨d,by rw [h,mul_comm]⟩
  have mono (u : ℕ) (i : u ∣ H) (a : ¬2 ∣ u) (b : ¬3 ∣ u) : u=1 := by
    rw [s] at i
    have c := (Nat.prime_two.coprime_iff_not_dvd.mpr a).symm.pow_right (m+4)
    have z := ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr b).symm.pow_right (r+1)
    have t := Nat.dvd_gcd (dvd_refl u) i
    rw [(c.mul_right z).gcd_eq_one] at t
    exact Nat.eq_one_of_dvd_one t
  have v : 6 ∣ H := by rw [s,pow_succ 2,pow_succ 3];exact ⟨2^(m+3)*3^r,by ring⟩
  have dl : d ∣ H := ⟨y,h⟩
  have sq : d^2%6=(d%6)^2%6 := Nat.pow_mod _ _ _
  have kd : k%6=(d^2-1)%6 := by rw [e,Nat.add_sub_cancel]
  by_cases dv : 6 ∣ d
  · have ko : k%6=5 := by rw [Nat.mod_eq_zero_of_dvd dv] at sq;norm_num at sq;omega
    let M := k^2-1
    have b : M+1=k^2 := Nat.sub_add_cancel (by nlinarith)
    have u : (k:ZMod M)^2*↑(1:ℕ)=↑(1:ℕ) := by
      rw [Nat.cast_one,mul_one,←Nat.cast_pow,←b,Nat.cast_add,ZMod.natCast_self];simp
    have mm : 6 ∣ M := by
      have l : k^2%6=1 := by rw [Nat.pow_mod,ko]
      omega
    have f : M ∣ y := by
      have g := ZMod.castHom mm (ZMod 6)
      have ny : (y:ZMod 6)≠1 ∧ (y:ZMod 6)≠ -1 := by
        have yv : y%6≠1 ∧ y%6≠5 := by
          have q : ¬(¬2 ∣ y ∧ ¬3 ∣ y) := fun h => (show y≠1 by omega) (mono y hy h.1 h.2)
          omega
        rw [←ZMod.natCast_mod y 6]
        have := Nat.mod_lt y (by decide : 0<6)
        interval_cases y%6 <;> first | omega | decide
      have kv : (k:ZMod 6)= -1 := by rw [←ZMod.natCast_mod k 6,ko];decide
      rcases cycle pa M u with t|t|t|t|t
      · exact t
      all_goals have w := congrArg g t; simp [kv] at w;tauto
    have div : k-1 ∣ H := (show k-1 ∣ M from ⟨k+1,by nlinarith [Nat.sub_add_cancel (by omega : 1≤k)]⟩).trans (f.trans hy)
    obtain ⟨i,hi⟩ : 2 ∣ k-1 := by omega
    have kk : k%4=3 := by
      have z : d^2%4=0 := by
        obtain ⟨i,gi⟩ : 2 ∣ d := by omega
        rw [gi,mul_pow]
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
      omega
    have := mono i ((dvd_mul_left i 2).trans (hi ▸ div)) (by omega) (by omega)
    omega
  have vq : 2 ∣ y ∧ 2 ∣ k ∨ 3 ∣ y ∧ 3 ∣ k := by
    rw [h] at v
    have two := Nat.prime_two.dvd_mul.mp (show 2 ∣ d*y by omega)
    have three := (show Nat.Prime 3 by decide).dvd_mul.mp (show 3 ∣ d*y by omega)
    have cases : d%6=1 ∨ d%6=2 ∨ d%6=3 ∨ d%6=4 ∨ d%6=5 := by omega
    rcases cases with t|t|t|t|t <;> rw [t] at sq <;> norm_num at sq <;> omega
  have f : k ∣ H := by
    apply Dvd.dvd.trans _ hy
    rcases modK pa with t|t|t
    · exact t
    all_goals rcases vq with w|w <;> have := w.2.trans t <;> omega
  have g : (d-1)*(d+1)=k := by nlinarith [Nat.sub_add_cancel (by omega : 1≤d)]
  have l1 := (dvd_mul_right (d-1) (d+1)).trans (show (d-1)*(d+1) ∣ H by rw [g];exact f)
  have l2 := (dvd_mul_left (d+1) (d-1)).trans (show (d-1)*(d+1) ∣ H by rw [g];exact f)
  by_cases u : 2 ∣ d
  · by_cases w : 3 ∣ d-1
    · have := mono _ l2 (by omega) (by omega);omega
    have := mono _ l1 (by omega) w;omega
  have od : 3 ∣ d := by by_contra no;have := mono _ dl u no;omega
  by_cases g : d%4=1
  · obtain ⟨i,hi⟩ : 2 ∣ d+1 := by omega
    have := mono i ((dvd_mul_left i 2).trans (hi ▸ l2)) (by omega) (by omega)
    omega
  obtain ⟨i,hi⟩ : 2 ∣ d-1 := by omega
  have := mono i ((dvd_mul_left i 2).trans (hi ▸ l1)) (by omega) (by omega)
  omega
end BitRace.Shift
