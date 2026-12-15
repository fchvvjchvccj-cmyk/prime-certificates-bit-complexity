import TriBound
import TriRoot

/-! 把有向整数余类直接接到有限进位矛盾。 -/
namespace BitRace.Tri
open BitRace.Hidden BitRace.TwinTrace

theorem forbid {N H L R c q y : ℤ} (big : 10000≤H)
    (lo : 1≤c) (hi : c≤9) (odd : c%2=1) (lm : L%4=2)
    (l1 : 100*|L-2*H|≤H) (r1 : 100*|R|≤H)
    (form : N+c=H*(H*L+R)) (prod : N=q*y)
    (qp : 1<q) (yp : 1<y) (qo : q%2=1) (yo : y%2=1)
    (ho : H%2=1) (free : y≠c) (sig : H ∣ q-1 ∨ H ∣ q+1) : False := by
  have ev (a : ℤ) (h : a*H%2=0) : a%2=0 := by
    rw [Int.mul_emod,ho] at h
    omega
  rcases sig with z|z
  · obtain ⟨a,ha⟩ := z
    have eq : q=a*H+1 := by linarith
    have ea : a%2=0 := ev _ (by omega)
    have pa : 2≤a := by
      by_contra! bad
      have : a≤0 := by omega
      nlinarith
    have dy : H ∣ y+c := ⟨H*L+R-a*y,by
      linear_combination form-prod-y*ha⟩
    obtain ⟨b,hb⟩ := dy
    have eb : b%2=0 := ev _ (by rw [mul_comm,←hb];omega)
    have pb : 2≤b := by
      by_contra! bad
      have : b≤0 := by omega
      nlinarith
    apply oriented big lo hi odd lm l1 r1 pa pb ea eb form
    exact .inl (by rw [prod,eq,show y=b*H-c by linarith])
  · obtain ⟨a,ha⟩ := z
    have eq : q=a*H-1 := by linarith
    have ea : a%2=0 := ev _ (by omega)
    have pa : 2≤a := by
      by_contra! bad
      have : a≤0 := by omega
      nlinarith
    have dy : H ∣ y-c := ⟨a*y-(H*L+R),by
      linear_combination prod-form+y*ha⟩
    obtain ⟨b,hb⟩ := dy
    have eb : b%2=0 := ev _ (by rw [mul_comm,←hb];omega)
    have pb : 2≤b := by
      by_contra! bad
      have : b≤ -1 := by
        have : b≠0 := by intro h;rw [h,mul_zero] at hb;omega
        omega
      nlinarith
    apply oriented big lo hi odd lm l1 r1 pa pb ea eb form
    exact .inr (by rw [prod,eq,show y=b*H+c by linarith])

theorem packet {n : ℕ} (pos : 0<n) (odd : ¬2 ∣ n) (x : ZMod n) (j k w : ℕ)
    (cp : ((k^2-(j+2)^2)*(k^2-j^2)).Coprime n) (large : j+2≤k)
    (hit : test x (D x (j+1)) (D x k)=0) (ne : (D x w-2)^2≠0)
    (ban : ∀ q e, Nat.Prime q → q ∣ n → Signed e q → Side j k e → ¬e ∣ w → q=n) :
    n.Prime := by
  obtain ⟨q,e,hq,d,u,m,z⟩ := direction pos odd x j k w cp large hit ne
  rwa [←ban q e hq d u m z]

end BitRace.Tri
