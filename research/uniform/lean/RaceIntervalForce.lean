import RaceIntervalBand

/-! 精确部分 A 只需要自己的素支撑。粗糙余块不需要分解。 -/
namespace BitRace.Interval
open BitRace.CubicGate.Actual.Parts
variable {n A C H B N E r : ℕ}

theorem force (_a : 0<A) (b : 0<B) (take : A*B ∣ N) (pos : 0<N)
    (ev : E ∣ N) (tags : ∀ q, Nat.Prime q → q ∣ A → ¬E ∣ N/q)
    (last : ¬E ∣ N/B) (rough : ∀ p, Nat.Prime p → p ∣ B → H≤p) :
    ∃ f, H≤f ∧ f ∣ B ∧ A*f ∣ E := by
  obtain ⟨k,e⟩ := ev
  have kp := Nat.pos_of_mul_pos_left (e ▸ pos : 0<E*k)
  have miss (q : ℕ) (h : ¬E ∣ N/q) : ¬q ∣ k := by
    intro d
    exact h (Nat.dvd_div_of_mul_dvd (by rw [e,mul_comm q];exact Nat.mul_dvd_mul_left E d))
  have g : Nat.gcd A k=1 := by
    by_contra no
    obtain ⟨q,p,d⟩ := Nat.exists_prime_and_dvd no
    exact miss q (tags _ p (d.trans (Nat.gcd_dvd_left ..))) (d.trans (Nat.gcd_dvd_right ..))
  have u : rem A k=A := by simp [rem,g]
  have v : rem B k ∣ B := ⟨_,(restore B k).symm.trans (mul_comm ..)⟩
  have h : rem B k ≠ 1 := by
    intro eq
    have t := restore B k
    rw [eq,mul_one] at t
    exact miss B last (t ▸ Nat.gcd_dvd_right B k)
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd h
  have lo := (rough p pr (dv.trans v)).trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos v b) dv)
  rw [e] at take
  have j := divide [⟨A,1⟩,⟨B,1⟩] kp (by simpa [mass] using take : mass [⟨A,1⟩,⟨B,1⟩] ∣ E*k)
  exact ⟨_,lo,v,by simpa [actualMass,u] using j⟩

theorem prime (big : 1<n) (a : 4≤A) (hp : 0<H) (pr : r.Prime) (d : r ∣ n)
    (dir : r ≡ 1 [MOD E] ∨ r ≡ n [MOD E])
    (side : (n=A*C+1 ∧ E ∣ n-1) ∨ (n+1=A*C ∧ E ∣ n+1))
    (extra : ∃ f, H≤f ∧ f ∣ B ∧ A*f ∣ E)
    (no : Band n A C H) : n.Prime := by
  by_contra bad
  obtain ⟨f,hf,_,fd⟩ := extra
  have per : n^2 ≡ 1 [MOD E] := by
    rcases side with h|h
    · simpa using (((Nat.modEq_iff_dvd' big.le).mpr h.2).symm.pow 2)
    · have z := Nat.modEq_zero_iff_dvd.mpr h.2
      have h1 := z.mul_right n
      rw [add_mul,one_mul,zero_mul,←sq] at h1
      have h2 : 0 ≡ 1+n [MOD E] := by rw [add_comm 1];exact z.symm
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl n) (h1.trans h2)
  obtain ⟨x,y,hx,hy,eq,dx,dy⟩ := Duo.orient big pr d dir per bad
  obtain ⟨t,tx⟩ := (Nat.modEq_iff_dvd' hx.le).mp (dx.of_dvd fd).symm
  have tp := Nat.pos_of_mul_pos_left (tx ▸ (by omega : 0<x-1) : 0<A*f*t)
  have ex : x=1+t*(A*f) := by rw [mul_comm t];omega
  rcases side with ⟨sn,h⟩|⟨sn,h⟩
  · have l := ((Nat.modEq_iff_dvd' big.le).mpr h).symm
    obtain ⟨u,uy⟩ := (Nat.modEq_iff_dvd' hy.le).mp ((dy.trans l).of_dvd fd).symm
    have up := Nat.pos_of_mul_pos_left (uy ▸ (by omega : 0<y-1) : 0<A*f*u)
    apply center (s:=1) a (by decide) _ hp hf eq hx hy tp up ex _ no
    · rw [sn];push_cast;ring
    · rw [mul_comm (u:ℤ)];exact_mod_cast (by omega : y=1+A*f*u)
  · obtain ⟨u,uy⟩ := Nat.modEq_zero_iff_dvd.mp (((dy.add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr h)).of_dvd fd)
    have up := Nat.pos_of_mul_pos_left (uy ▸ Nat.succ_pos y : 0<A*f*u)
    apply center (s:= -1) a (by decide) _ hp hf eq hx hy tp up ex _ no
    · have j := Int.ofNat_inj.mpr sn
      push_cast at j;linarith
    · have j := Int.ofNat_inj.mpr uy
      push_cast at j ⊢;linarith

end BitRace.Interval
