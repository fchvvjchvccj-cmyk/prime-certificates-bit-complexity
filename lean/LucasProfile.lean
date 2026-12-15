import LucasSmooth

namespace LucasSmooth
open LucasQuart
theorem noZ {a b H : ℤ} {h r : ℕ} (big : 4≤H)
    (bad : H≠24) (hH : H=2^h*3^r) (dv : 4 ∣ H)
    (pa : 1≤a) (pb : 1≤b) (eq : H*(a*b)+b-a=H*(H^2+1)) : False := by
  let k := H^2+1-a*b
  have s : b-a=k*H := by unfold k;linear_combination eq
  have r : form k a H=1-k := by unfold form;unfold k at s ⊢;linear_combination -a*s
  have lim : |k| * (H-1)≤H^2+1 := by
    have ct : a*b=H^2+1-k := by unfold k;ring
    rcases le_total 0 k with m|m
    · rw [abs_of_nonneg m];nlinarith
    rw [abs_of_nonpos m];nlinarith
  have nz : k≠0 := by
    intro z
    unfold form at r
    rw [z] at r
    rcases le_or_gt a H with l|l <;> nlinarith
  have no : k≠1 := by
    intro z
    unfold form at r
    rw [z] at r
    have q : (2*a+H)^2=5*H^2 := by nlinarith
    have pr : Prime (5:ℤ) := by norm_num
    obtain ⟨t,w⟩ := pr.dvd_of_dvd_pow (show (5:ℤ) ∣ (2*a+H)^2 from ⟨_,q⟩)
    rw [w] at q
    have d := pr.dvd_of_dvd_pow (show (5:ℤ) ∣ H^2 from ⟨t^2,by nlinarith⟩)
    rw [hH] at d
    have := unit2 (by decide : (5:ℤ)%2=1) (strip (by decide) _ d)
    omega
  have e : 8 ∣ k ∨ 4 ∣ k-1 := by
    unfold form at r
    obtain ⟨t,w⟩ := dv
    have v : 4 ∣ a^2-1+k := ⟨4*t^2-k*a*t,by rw [w] at r;linear_combination r⟩
    have g : a^2%8=0 ∨ a^2%8=1 ∨ a^2%8=4 := by
      rw [sq,Int.mul_emod]
      have l := Int.emod_nonneg a (by decide : (8:ℤ)≠0)
      have u := Int.emod_lt_of_pos a (by decide : (0:ℤ)<8)
      interval_cases a%8 <;> decide
    by_cases z : 4 ∣ k-1
    · exact Or.inr z
    obtain ⟨i,u⟩ : 2 ∣ k := by omega
    have f : 8 ∣ a^2-1+k := ⟨2*t^2-i*a*t,by rw [w,u] at r;rw [u];linear_combination r⟩
    omega
  have size : 3≤ |k| := by rw [abs_eq_max_neg];omega
  have eight : k%2=0 → 8 ∣ k := by omega
  have ev : k%2=0 → 8≤ |k| := by rw [abs_eq_max_neg];omega
  rcases le_total a H with l|l
  · obtain ⟨d,i,u,_,v⟩ := down size ev (congrArg abs r)
      (by rw [abs_of_pos (by omega : 0<a),abs_of_pos (by omega : 0<H)];exact l)
    exact forbid big bad dv hH lim size eight u v
  have q : |form k (-H) a|= |1-k| := by
    rw [show form k (-H) a= -form k a H by unfold form;ring,abs_neg,r]
  obtain ⟨d,i,u,v,_⟩ := down size ev q
    (by rw [abs_neg,abs_of_pos (by omega : 0<a),abs_of_pos (by omega : 0<H)];exact l)
  exact forbid big bad dv hH lim size eight (d:= -d) (i:=i) (by rw [neg_sq,u]) (by rw [neg_mul,←v,neg_neg])

structure Profile (n H : ℕ) : Prop where
  big : 4≤H
  four : 4 ∣ H
  smooth : ∃ h r : ℕ, H=2^h*3^r
  bad : H≠24
  shape : n+1=H^4+H^2

theorem exclude {n H : ℕ} (s : Profile n H) {x : ℕ}
    (hx : 1<x) (dx : x ∣ n) (dir : x ≡ 1 [MOD H]) : False := by
  obtain ⟨h,r,w⟩ := s.smooth
  have b24 := s.bad
  have hp := s.big
  have sh : n+1=H*(H*(H^2+1)) := by rw [s.shape];ring
  obtain ⟨y,eq⟩ := dx
  obtain ⟨a,ea⟩ := (Nat.modEq_iff_dvd' hx.le).mp dir.symm
  have dy : H ∣ y+1 := by
    have t : H ∣ (x-1)*y := by rw [ea];exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    convert Nat.dvd_sub (show H ∣ n+1 from ⟨_,sh⟩) t using 1
    rw [Nat.sub_mul,one_mul,eq];have : y≤x*y := by nlinarith
    omega
  obtain ⟨b,eb⟩ := dy
  have pa : 1≤a := by by_contra! z; rw [show a=0 by omega,mul_zero] at ea;omega
  have pb : 1≤b := by by_contra! z; rw [show b=0 by omega,mul_zero] at eb;omega
  have e : H*(a*b)+b=H*(H^2+1)+a := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<H by omega)
    rw [mul_add H _ a,←sh,eq,show x=H*a+1 by omega]
    nlinarith only [congrArg (fun z : ℕ => (H*a+1)*z) eb]
  apply noZ (a:=a) (b:=b) (H:=H) (h:=h) (r:=r) (by omega)
    (by omega) (by exact_mod_cast w) (by exact_mod_cast s.four) (by omega) (by omega)
  rw [sub_eq_iff_eq_add]
  exact_mod_cast e

theorem close {n H p : ℕ} (sh : Profile n H) (pr : p.Prime) (dv : p ∣ n)
    (dir : H ∣ p-1 ∨ H ∣ p+1) : n.Prime := by
  have d : H ∣ n+1 := by rw [sh.shape];exact dvd_add (dvd_pow_self _ (by decide)) (dvd_pow_self _ (by decide))
  have g := sh.big
  have e := sh.shape
  obtain ⟨v,hv⟩ := dv
  by_cases a : v=1
  · rwa [hv,a,mul_one]
  have h : 1<v := by
    by_contra! l
    have f : v=0 := by omega
    rw [f,mul_zero] at hv
    nlinarith [show 0≤(H:ℕ)^4 by positivity]
  obtain ⟨x,hx,_,dx,ex⟩ := BitRace.Hidden.complementary hv pr.one_lt h d dir
  exact (exclude sh hx dx ex).elim

end LucasSmooth
