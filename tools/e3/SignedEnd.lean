import tools.e3.SignedField
namespace BitRace.Signed

def Side (P x : ℕ) : Prop := ∃ d k : ℤ, d*d=1 ∧ d*x=1+P*k

variable {P M n h T H h' j q e : ℕ}

theorem side (big : 1≤q) (dir : P ∣ q-1 ∨ P ∣ q+1) : Side P q := by
  rcases dir with ⟨k,hk⟩|⟨k,hk⟩
  · refine ⟨1,k,by norm_num,?_⟩
    rw [one_mul,← Nat.cast_mul]; omega
  refine ⟨-1,-(k:ℤ),by norm_num,?_⟩
  rw [mul_neg,← Nat.cast_mul]; omega

theorem auxOrder (odd : Odd M) (pr : q.Prime) (dv : q ∣ M)
    (ht : 2^j ∣ 4*h) (hit : D (T:ZMod M) h=0) : Side (2^j) q := by
  let : Fact q.Prime := ⟨pr⟩
  have a : D (T:ZMod q) h=0 := by
    simpa only [traceMap,map_natCast,map_zero] using congrArg (ZMod.castHom dv (ZMod q)) hit
  have oq : Odd q := by
    apply Nat.not_even_iff_odd.mp
    exact fun he => Nat.not_even_iff_odd.mpr odd
      (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans dv))
  obtain ⟨x,y,xy,s⟩ := roots q T
  obtain ⟨l,pl,dl,o,d,neg,dir,_⟩ := component pr.one_lt oq xy s (liftHit s a)
    (w:=1) (by simp) one_ne_zero
  have eql := (Nat.prime_dvd_prime_iff_eq pl pr).mp dl
  subst l
  have f := full ht d neg
  exact side pr.one_lt.le (dir.imp (f.trans ·) (f.trans ·))

theorem inheritSide (pos : 0<M) (all : ∀ l : ℕ, l.Prime → l ∣ M → Side P l)
    (dv : e ∣ M) : Side P e := by
  induction e using Nat.recOnMul with
  | zero => rw [zero_dvd_iff] at dv; omega
  | one => exact ⟨1,0,by norm_num,by simp⟩
  | prime l pr => exact all l pr dv
  | mul a b ia ib =>
    obtain ⟨d,k,sd,ka⟩ := ia ((dvd_mul_right a b).trans dv)
    obtain ⟨f,u,sf,ub⟩ := ib ((dvd_mul_left b a).trans dv)
    refine ⟨d*f,k+u+P*k*u,?_,?_⟩
    · linear_combination f^2*sd+sf
    push_cast
    linear_combination f*b*ka+(1+P*k)*ub

/-- 两种辅助门共用一个条件定理，H、h' 可与主迹无关。 -/
theorem prime (big : 1<n) (odd : Odd n) (om : Odd M) (co : M.Coprime n)
    (shape : 2^j ∣ M-1 ∨ 2^j ∣ M+1) (ht : 4*h=2^j*M)
    (hit : D (T:ZMod n) h=0) (miss : D (T:ZMod n) M ≠ T)
    (ah : 2^j ∣ 4*h') (aux : D (H:ZMod M) h'=0)
    (exclude : ∀ q e : ℕ, q.Prime → q ∣ n → q<n → 1<e → e ∣ M →
      Side (2^j) e → Side (2^j*e) q → False) : n.Prime := by
  obtain ⟨l,d,pr,dv,ed,em,dir⟩ := mainOrder big odd om co shape ht hit miss
  have pos : 0<M := by have := Nat.odd_iff.mp om; omega
  have a := inheritSide pos (fun _ p v => auxOrder om p v ah aux) em
  rcases (Nat.le_of_dvd (by omega : 0<n) dv).eq_or_lt with eq|lt
  · exact eq ▸ pr
  exact (exclude l d pr dv lt ed em a (side pr.one_lt.le dir)).elim

end BitRace.Signed
