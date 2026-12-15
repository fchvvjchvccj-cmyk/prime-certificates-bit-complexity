import ForkLocal

/-! 全部错误方向封闭于乘法，与输入余类冲突。 -/
namespace BitRace.ForkGate
open BitRace.Hidden BitRace.TwinTrace BitRace.GaussGate

theorem exclude {n F p r : ℕ} (shape : n+1=F*r*(4*r-3))
    (div : p ∣ r-2) (big : 2≤r)
    (avoid : ¬p ∣ 10*F*(10*F-2)) : ¬Signed p n := by
  obtain ⟨k,hk⟩ := div
  have hr : r=p*k+2 := by omega
  have eq : n+1=10*F+p*(F*k*(4*(p*k)+13)) := by
    rw [shape,hr,show 4*(p*k+2)-3=4*(p*k)+5 by omega]
    ring
  have fg : 0<F := by by_contra! z; rw [show F=0 by omega] at shape; simp at shape
  have sub : 10*F=n+1-p*(F*k*(4*(p*k)+13)) := by omega
  have sub' : 10*F-2=n-1-p*(F*k*(4*(p*k)+13)) := by omega
  intro bad
  apply avoid
  rcases bad with d|d
  · exact dvd_mul_of_dvd_right (by rw [sub'];exact Nat.dvd_sub d (dvd_mul_right _ _)) _
  · exact dvd_mul_of_dvd_left (by rw [sub];exact Nat.dvd_sub d (dvd_mul_right _ _)) _

theorem globalChoice {n p r : ℕ} (pos : 0<n) (bad : ¬Signed p n)
    (all : ∀ q, Nat.Prime q → q ∣ n → Signed r q ∨ Signed p q) :
    ∃ q, Nat.Prime q ∧ q ∣ n ∧ Signed r q :=
  select pos bad all

theorem primePower {n H r p u a : ℕ}
    (rp : r.Prime) (ro : r%2=1) (hh : 1≤H) (bound : Window r H)
    (shape : n+1=2*H*r*(4*r-3)) (pp : p.Prime) (ap : 1≤a)
    (dp : r-2=u*p^a) (avoid : ¬p ∣ 10*(2*H)*(10*(2*H)-2))
    (x : ZMod n) (hit : D x (r-1)=x) (guard : IsUnit (D x u-2)) : n.Prime := by
  have big := rp.one_lt
  have pos : 1<n := by
    have low : 2*1*2*5≤2*H*r*(4*r-3) := by gcongr <;> omega
    omega
  have odd : ¬2 ∣ n := by
    have : 2 ∣ n+1 := by rw [shape];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    omega
  have dv : p ∣ r-2 := by
    rw [dp]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  apply finish rp ro hh bound shape
  apply globalChoice (by omega) (exclude shape dv big avoid)
  intro q pr qn
  have : Fact q.Prime := ⟨pr⟩
  exact residue pr qn odd rp pp (by omega : r-2+2=r) dp x
    (by rwa [show r-2+1=r-1 by omega]) (guard.map (ZMod.castHom qn (ZMod q))).ne_zero

theorem twin {n H r : ℕ}
    (rp : r.Prime) (ro : r%2=1) (hh : 1≤H) (bound : Window r H)
    (shape : n+1=2*H*r*(4*r-3)) (pp : (r-2).Prime)
    (avoid : ¬r-2 ∣ 10*(2*H)*(10*(2*H)-2))
    (x : ZMod n) (hit : D x (r-1)=x) (guard : IsUnit (x-2)) : n.Prime :=
  primePower rp ro hh bound shape pp (a:=1) (by decide) (u:=1)
    (by simp) avoid x hit guard

end BitRace.ForkGate
