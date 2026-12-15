import PlusDown
namespace BitRace.Plus

def Clean (H : ℕ) := ∀ a k d, 0<a → 3≤k → d^2=k+1 → d<H → Path k d a H → False

theorem cleanPrime {H : ℕ} (hp : Nat.Prime H) : Clean H := by
  intro a k d _ l e u p
  rcases (Nat.dvd_prime hp).mp (common p).2 with h|h <;> subst d <;> nlinarith

theorem gate {n H : ℕ} (h : 2≤H) (shape : n+H^2=H^4+1) (clean : Clean H)
    (wit : ∃ q, Nat.Prime q ∧ q ∣ n ∧ H ∣ q-1) : n.Prime := by
  obtain ⟨q,p,⟨y,rfl⟩,a,ha⟩ := wit
  have pos := p.one_lt
  have qa : q=1+a*H := by rw [mul_comm];omega
  have ap : 0<a := by by_contra! no;rw [show a=0 by omega,zero_mul] at qa;omega
  by_cases o : y=1
  · simpa [o]
  have up : 1<y := by
    by_contra! g
    rw [show y=0 by omega,mul_zero] at shape
    nlinarith [show 1≤H^2 by nlinarith]
  have eq : y+H*(a*y+H)=1+H*H^3 := by rw [qa] at shape;nlinarith
  have le : a*y+H≤H^3 := by
    apply le_of_mul_le_mul_left _ (show 0<H by omega)
    omega
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le le
  have yb : y=1+b*H := by nlinarith [congrArg (H*·) hb]
  have bp : 0<b := by by_contra! no;rw [show b=0 by omega,zero_mul] at yb;omega
  rw [qa,yb] at shape
  exfalso
  rcases le_total a b with l|l
  · obtain ⟨k,d,i,j,u,p',_⟩ := reduce h ap l shape
    exact clean a k d ap i j u p'
  · rw [mul_comm (1+a*H)] at shape
    obtain ⟨k,d,i,j,u,p',_⟩ := reduce h bp l shape
    exact clean b k d bp i j u p'

theorem prime {n H : ℕ} (h : H.Prime) (shape : n+H^2=H^4+1)
    (wit : ∃ q, Nat.Prime q ∧ q ∣ n ∧ H ∣ q-1) : n.Prime :=
  gate h.two_le shape (cleanPrime h) wit

end BitRace.Plus
