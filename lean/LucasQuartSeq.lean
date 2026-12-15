import LucasQuart

namespace LucasQuart

theorem thirds (k : ℤ) (o : k%2=1) (i : ℕ) (even : seq k i%2=0) :
    k^2+1 ∣ seq k i := by
  match i with
  | 0 => simp [seq]
  | 1 => norm_num [seq] at even
  | 2 => simp [seq,o] at even
  | j+3 =>
    have e : seq k (j+3)=(k^2+1)*seq k (j+1)+k*seq k j := by
      rw [seq,seq];ring
    rw [e] at even ⊢
    have z : seq k j%2=0 := by
      rw [Int.add_emod,Int.mul_emod,Int.add_emod (k^2),sq,Int.mul_emod k k,
        Int.mul_emod k (seq k j),o] at even
      norm_num at even
      omega
    exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right (thirds k o j z) _)

theorem fourth (i : ℕ) (hit : 16 ∣ seq (-8) i) : 11 ∣ seq (-8) i := by
  match i with
  | 0 => simp [seq]
  | 1 | 2 | 3 => norm_num [seq] at hit
  | j+4 =>
    have e : seq (-8) (j+4)= -528*seq (-8) (j+1)+65*seq (-8) j := by
      rw [seq,seq,seq];ring
    rw [e] at hit ⊢
    have l := fourth j (by omega)
    omega

theorem oddDiv {z : ℤ} (o : z%2=1) {m : ℤ} (i : ℕ) (v : z ∣ m*2^i) :
    z ∣ m := by
  induction i with
  | zero => simpa using v
  | succ i ih =>
    apply ih
    rw [pow_succ,←mul_assoc] at v
    obtain ⟨t,e⟩ := v
    have g := congrArg (fun j : ℤ => j%2) e
    rw [Int.mul_emod z,o] at g
    have h : t%2=0 := by omega
    exact ⟨t/2,by nlinarith [congrArg (fun i : ℤ => z*i) (show t=2*(t/2) by omega)]⟩

theorem force {H k d m : ℤ} {i h : ℕ} (mh : m=1 ∨ m=3)
    (big : 4≤H) (mix : m=3 → 48≤H)
    (hH : H=m*2^h) (lim : |k| * (H-1)≤H^2+1)
    (size : 3≤ |k|) (eight : k%2=0 → 8 ∣ k)
    (sqe : d^2= |1-k|) (factor : H=d*seq k i) : False := by
  have dv : seq k i ∣ H := ⟨d,by rw [factor,mul_comm]⟩
  have sm : |k|≤H+2 := by nlinarith
  have md : 0 < m := by omega
  by_cases even : k%2=0
  · have od : d%2=1 := by
      rw [sq] at sqe
      have par := congrArg (fun j : ℤ => j%2) sqe
      rw [Int.mul_emod d d] at par
      simp only [abs_eq_max_neg] at par sqe
      by_contra! a
      rw [show d%2=0 by omega] at par
      omega
    have dd := oddDiv od h (m:=m) (by rw [←hH];exact ⟨_,factor⟩)
    have u := Int.le_of_dvd md (show |d| ∣ m by simpa using dd)
    have ef := eight even
    have e : k= -8 ∧ m=3 := by
      have : d^2≤ m^2 := by nlinarith [sq_abs d,abs_nonneg d]
      have range := abs_le.mp u
      have dn : -3≤d := by omega
      have dp : d≤3 := by omega
      simp only [abs_eq_max_neg] at size sqe
      interval_cases d <;> norm_num at sqe od <;> omega
    obtain ⟨rfl,rfl⟩ := e
    have hh : 4≤h := by
      by_contra! a
      interval_cases h <;> norm_num at hH <;> have := mix rfl <;> omega
    have f : (16:ℤ) ∣ H := by
      rw [hH];exact dvd_mul_of_dvd_right (pow_dvd_pow (2:ℤ) hh) _
    rw [factor] at f
    have l : 16 ∣ seq (-8) i := by
      norm_num at sqe
      have : d=3 ∨ d= -3 := by
        obtain ⟨r1,r2⟩ := abs_le.mp u
        interval_cases d <;> norm_num at *
      rcases this with rfl|rfl <;> omega
    have z := (fourth i l).trans dv
    rw [hH] at z
    exact (by decide : ¬ (11:ℤ) ∣ 3) (oddDiv (by decide) h z)
  have ko : k%2=1 := by omega
  by_cases a : seq k i%2=0
  · have w := (thirds k ko i a).trans dv
    have u : (k^2+1)%4=2 := by
      obtain ⟨t,hk⟩ : ∃ t : ℤ,k=2*t+1 := ⟨k/2,by omega⟩
      rw [hk,show (2*t+1)^2+1=4*(t*t+t)+2 by ring];omega
    let z := (k^2+1)/2
    have o : z%2=1 := by unfold z;omega
    have t : z ∣ H := dvd_trans (show z ∣ k^2+1 from ⟨2,by unfold z;omega⟩) w
    rw [hH] at t
    have v := Int.le_of_dvd md (oddDiv o h t)
    unfold z at v
    have : 9≤k^2 := by nlinarith [sq_abs k]
    omega
  rw [hH] at dv
  have v := oddDiv (show seq k i%2=1 by omega) h dv
  have w := Int.le_of_dvd md (show |seq k i| ∣ m by simpa using v)
  have e : H≤ |d| * m := by
    calc
      _ = |d| * |seq k i| := by rw [←abs_mul,←factor,abs_of_pos (by omega)]
      _ ≤ _ := mul_le_mul_of_nonneg_left w (abs_nonneg _)
  have f : |d|^2≤H+3 := by rw [sq_abs,sqe];simp only [abs_eq_max_neg] at *;omega
  rcases mh with rfl|rfl
  · nlinarith
  have := mix rfl
  nlinarith

end LucasQuart
