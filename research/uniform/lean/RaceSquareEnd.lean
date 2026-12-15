import RaceSquareBounds

namespace BitRace.Square
open BitRace.CubicGate.Actual.Parts
variable {n r M E S A B : ℕ}

/-- 同一真实素因子上两个降阶事件给出乘积，不要求两标签互素。 -/
theorem blocks (a : 0<A) (b : 0<B) (p : 0<S) (take : A*B ∣ S)
    (dv : E ∣ S) (da : ¬ E ∣ S/A) (db : ¬ E ∣ S/B) :
    ∃ f g, 1<f ∧ 1<g ∧ f ∣ A ∧ g ∣ B ∧ f*g ∣ E := by
  obtain ⟨k,h⟩ := dv
  have kp := Nat.pos_of_mul_pos_left (h ▸ p : 0<E*k)
  have get (x : ℕ) (xp : 0<x) (miss : ¬ E ∣ S/x) : 1<rem x k ∧ rem x k ∣ x := by
    have y : rem x k ∣ x := ⟨_,(restore x k).symm.trans (mul_comm ..)⟩
    refine ⟨?_,y⟩
    have pos := Nat.pos_of_dvd_of_pos y xp
    by_contra! h'
    have e := restore x k
    rw [show rem x k=1 by omega,mul_one] at e
    apply miss
    exact Nat.dvd_div_of_mul_dvd (by
      rw [h,mul_comm x];exact Nat.mul_dvd_mul_left E (e ▸ Nat.gcd_dvd_right x k))
  rw [h] at take
  exact ⟨_,_,(get A a da).1,(get B b db).1,(get A a da).2,(get B b db).2,
    divide [⟨A,1⟩,⟨B,1⟩] kp (by simpa [mass] using take) |>
      fun d => by simpa [actualMass] using d⟩

def Signs (M A : ℕ) : Prop :=
  ∀ f, 1<f → f ∣ A → ∃ i : ℕ, 0 < i ∧ ∃ z : ℤ, |z| ≤ i ∧ (f:ℤ)=i*(M:ℤ)+z

theorem sound (big : 1<n) (mp : 3≤M) (pn : 0<S)
    (a : 0<A) (b : 0<B) (take : A*B ∣ S)
    (sa : Signs M A) (sb : Signs M B)
    (pr : r.Prime) (d : r ∣ n) (dv : E ∣ S)
    (dir : r ≡ 1 [MOD E] ∨ r ≡ n [MOD E])
    (side : n ≡ 1 [MOD E] ∨ n+1 ≡ 0 [MOD E])
    (da : ¬ E ∣ S/A) (db : ¬ E ∣ S/B) (clean : Clean n M) : n.Prime := by
  by_contra bad
  have per : n^2 ≡ 1 [MOD E] := by
    rcases side with h|h
    · simpa using h.pow 2
    · have h1 := h.mul_right n
      rw [add_mul,one_mul,zero_mul,←sq] at h1
      have h2 : 0 ≡ 1+n [MOD E] := by rw [add_comm 1];exact h.symm
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl n) (h1.trans h2)
  obtain ⟨x,y,hx,hy,eq,dx,dy⟩ := Duo.orient big pr d dir per bad
  obtain ⟨f,g,hf,hg,df,dg,fg⟩ := blocks a b pn take dv da db
  obtain ⟨i,ip,l,al,ei⟩ := sa f hf df
  obtain ⟨j,jp,v,av,ej⟩ := sb g hg dg
  have low {w q : ℕ} {z : ℤ} (pos : 0<q) (az : |z|≤q)
      (e : (w:ℤ)=q*(M:ℤ)+z) : q*(M-1)≤w := by
    apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (by omega : 1≤M)]
    linarith [(abs_le.mp az).1]
  have lo : i*j*(M-1)^2≤f*g := by
    rw [sq,←mul_mul_mul_comm];exact Nat.mul_le_mul (low ip al ei) (low jp av ej)
  have lp := Nat.mul_pos ip jp
  have large : 2*(i*j)+1<f*g := by
    have ma : 4≤(M-1)^2 := by nlinarith [show 2≤M-1 by omega]
    nlinarith
  obtain ⟨t,tx⟩ := (Nat.modEq_iff_dvd' hx.le).mp (dx.of_dvd fg).symm
  have tp : 0<t := Nat.pos_of_mul_pos_left (tx ▸ (by omega : 0<x-1) : 0<f*g*t)
  have ex : x=1+t*(f*g) := by rw [mul_comm t];omega
  obtain ⟨u,s,up,sg,ey⟩ : ∃ u : ℕ, ∃ s : ℤ, 0<u ∧ |s|≤1 ∧ (y:ℤ)=s+u*(f*g:ℕ) := by
    rcases side with h|h
    · obtain ⟨u,uy⟩ := (Nat.modEq_iff_dvd' hy.le).mp ((dy.trans h).of_dvd fg).symm
      refine ⟨u,1,Nat.pos_of_mul_pos_left (uy ▸ (by omega : 0<y-1) : 0<f*g*u),by decide,?_⟩
      rw [mul_comm (u:ℤ)]
      exact_mod_cast (by omega : y=1+f*g*u)
    · obtain ⟨u,uy⟩ := Nat.modEq_zero_iff_dvd.mp (((dy.add_right 1).trans h).of_dvd fg)
      refine ⟨u,-1,Nat.pos_of_mul_pos_left (uy ▸ Nat.succ_pos y : 0<f*g*u),by decide,?_⟩
      rw [mul_comm (u:ℤ)]
      push_cast
      have h1 := congrArg Nat.cast (α:=ℕ) (β:=ℤ) uy
      push_cast at h1
      linarith
  let c := (i:ℤ)*v+j*l
  have az : |l*v|≤((i*j:ℕ):ℤ) := by
    rw [abs_mul,Nat.cast_mul];exact mul_le_mul al av (abs_nonneg _) (by positivity)
  have ac : |c|≤2*((i*j:ℕ):ℤ) := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg i),abs_of_nonneg (Int.natCast_nonneg j)]
    rw [Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left av (Int.natCast_nonneg i),
      mul_le_mul_of_nonneg_left al (Int.natCast_nonneg j)]
  have sh : ((f*g:ℕ):ℤ)=(i*j:ℕ)*(M:ℤ)^2+c*M+l*v := by
    push_cast;rw [ei,ej];unfold c;ring
  obtain ⟨e,ok⟩ := four hx hy eq lp tp up large ex ey (abs_le.mp sg).1 sh
  obtain ⟨w1,w2,w3,w4⟩ := bounds (by exact_mod_cast tp : (1:ℤ)≤t)
    (by exact_mod_cast up : (1:ℤ)≤u) (by exact_mod_cast lp : (1:ℤ)≤(i*j:ℕ)) sg az ac
  exact clean _ _ _ _ _ (by positivity) (ceiling eq up mp lp lo ex ey (abs_le.mp sg).1) w1 w2 w3 w4 e ok

end BitRace.Square
