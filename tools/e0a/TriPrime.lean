import TriAux

/-! 把四个实际方向逐一接到有向整数式，四个辅助素性分别检查。 -/
namespace BitRace.Tri
open BitRace.Hidden BitRace.TwinTrace

theorem noProper {n s q H : ℕ} {i j : ℤ} (big : 10000 ≤ s) (ev : s%2=0)
    (form : (n:ℤ)=2*(s:ℤ)^6-4*(s:ℤ)^4-4*(s:ℤ)^2-7)
    (pos : 0<n) (odd : ¬2 ∣ n) (nine : ¬9 ∣ n)
    (hi : i=1 ∨ i= -1) (hj : j=1 ∨ j= -1)
    (val : (H:ℤ)=(s:ℤ)^2+i*s+j) (qp : Nat.Prime q) (d : q ∣ n)
    (sg : Signed H q) : q=n := by
  obtain ⟨y,hy⟩ := d
  by_cases one : y=1
  · rw [hy,one,mul_one]
  have yp : 1<y := by
    have : y≠0 := by intro z;rw [hy,z,mul_zero] at pos;omega
    omega
  have qo : ¬2 ∣ q := fun t => odd (hy.symm ▸ dvd_mul_of_dvd_left t y)
  have yo : ¬2 ∣ y := fun t => odd (hy.symm ▸ dvd_mul_of_dvd_right t q)
  have yy : y≠9 := by intro e; exact nine ⟨q,by rw [hy,e,mul_comm]⟩
  have h : i^2=1 := by rcases hi with rfl|rfl <;> norm_num
  have e : j^2=1 := by rcases hj with rfl|rfl <;> norm_num
  have sv : (s:ℤ)%2=0 := by omega
  obtain ⟨w,lm,l,r⟩ := window (by exact_mod_cast big : 10000 ≤ (s:ℤ)) sv h e
  have g := shape s i j h e
  rw [←form] at g
  have ho : ((s:ℤ)^2+i*s+j)%2=1 := by
    rw [sq,Int.add_emod,Int.add_emod ((s:ℤ)*s) (i*s),Int.mul_emod,Int.mul_emod i,sv]
    rcases hj with rfl|rfl <;> norm_num
  have qs : (H:ℤ) ∣ (q:ℤ)-1 ∨ (H:ℤ) ∣ (q:ℤ)+1 := by
    rcases sg with t|t
    · have a : (H:ℤ) ∣ ((q-1:ℕ):ℤ) := by exact_mod_cast t
      rw [Nat.cast_sub qp.one_lt.le,Nat.cast_one] at a
      exact .inl a
    · right; exact_mod_cast t
  rw [val] at qs
  have cc : 5-4*j=1 ∨ 5-4*j=9 := by omega
  have pq := qp.one_lt
  exact (forbid (q:=(q:ℤ)) (y:=(y:ℤ)) w (by omega) (by omega) (by omega) lm l r g
    (by exact_mod_cast hy) (by omega) (by omega) (by omega) (by omega) ho (by omega) qs).elim

theorem prime {n s : ℕ} (big : 10000 ≤ s) (ev : s%2=0)
    (form : (n:ℤ)=2*(s:ℤ)^6-4*(s:ℤ)^4-4*(s:ℤ)^2-7)
    (pos : 0<n) (odd : ¬2 ∣ n) (nine : ¬9 ∣ n)
    (plus : Nat.Prime (s*s+(s+1))) (minus : Nat.Prime (s*s-(s+1)))
    (plus' : Nat.Prime (s*s+(s-1))) (minus' : Nat.Prime (s*s-(s-1)))
    (cp : (((s*s)^2-(s+1)^2)*((s*s)^2-(s-1)^2)).Coprime n)
    (x : ZMod n) (ne : (x-2)^2≠0)
    (hit : test x (D x s) (D (D x s) s)=0) : n.Prime := by
  let : NeZero n := ⟨pos.ne'⟩
  have lt : s+1 ≤ s*s := by nlinarith
  have jm : s-1+2=s+1 := by omega
  rw [(congruences x s s 1 (by decide)).2.1] at hit
  apply packet pos odd x (s-1) (s*s) 1 (by rwa [jm]) (by omega)
    (by rwa [show s-1+1=s by omega]) (by rwa [D])
  intro q e pq d sig side out
  have go (a : ℕ) (pr : a.Prime) (dv : e ∣ a) (i j : ℤ)
      (hi : i=1 ∨ i= -1) (hj : j=1 ∨ j= -1) (v : (a:ℤ)=(s:ℤ)^2+i*s+j) : q=n := by
    have z := (Nat.dvd_prime pr).mp dv
    have t : e=a := z.resolve_left (fun k => out (by rw [k]))
    rw [t] at sig
    exact noProper big ev form pos odd nine hi hj v pq d sig
  unfold Side at side
  rw [jm] at side
  rcases side with (a|a)|(a|a)
  · apply go _ plus a 1 1 (.inl rfl) (.inl rfl)
    push_cast; ring
  · apply go _ minus a (-1) (-1) (.inr rfl) (.inr rfl)
    rw [Nat.cast_sub lt];push_cast;ring
  · apply go _ plus' a 1 (-1) (.inl rfl) (.inr rfl)
    rw [Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ s)];push_cast;ring
  · apply go _ minus' a (-1) 1 (.inr rfl) (.inl rfl)
    rw [Nat.cast_sub (by omega : s-1 ≤ s*s),Nat.cast_sub (by omega : 1 ≤ s)];push_cast;ring

end BitRace.Tri
