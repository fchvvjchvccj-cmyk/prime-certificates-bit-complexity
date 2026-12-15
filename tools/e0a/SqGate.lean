import SqEven
namespace BitRace.Sq
open Plus

theorem divBack {k d x y c : ℕ} (p : Path k d x y) (a : c ∣ x) (b : c ∣ y) : c ∣ d := by
  induction p with
  | base => exact b
  | @next x y z _ eq ih =>
    have t := dvd_mul_of_dvd_right a k
    rw [←eq] at t
    exact ih ((Nat.dvd_add_left b).mp t) a

theorem pathOdd {k d x t H : ℕ} (p : Path k d x H) (hk : 3≤k) (de : d^2=k+1)
    (eq : H=3*t^2) (lt : d<H) : ¬2 ∣ d := by
  intro ed
  obtain ⟨j,_,r⟩ := rep p
  have hi : 1 < j+1 := by
    by_contra! no
    rw [show j=0 by omega,show U k (0+1)=1 from rfl,mul_one] at r
    omega
  exact even hk de ed hi (r.symm.trans eq)

theorem twiceGate {n H t : ℕ} (eq : H=3*t^2) (et : 2 ∣ t) (h : 2≤H) (shape : n+H^2=H^4+1)
    (wit : ∃ q, Nat.Prime q ∧ q ∣ n ∧ 2*H ∣ q-1) : n.Prime := by
  obtain ⟨q,p,⟨y,rfl⟩,l,hl⟩ := wit
  let a := 2*l
  have ha : q-1=H*a := by unfold a;nlinarith
  have pos := p.one_lt
  have qa : q=1+a*H := by rw [mul_comm];omega
  have ap : 0<a := by by_contra! no;rw [show a=0 by omega,zero_mul] at qa;omega
  by_cases o : y=1
  · simpa [o]
  have up : 1<y := by
    by_contra! g
    rw [show y=0 by omega,mul_zero] at shape
    nlinarith [show 1≤H^2 by nlinarith]
  have eq' : y+H*(a*y+H)=1+H*H^3 := by rw [qa] at shape;nlinarith
  have le : a*y+H≤H^3 := by
    apply le_of_mul_le_mul_left _ (show 0<H by omega)
    omega
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le le
  have yb : y=1+b*H := by nlinarith [congrArg (H*·) hb]
  have bp : 0<b := by by_contra! no;rw [show b=0 by omega,zero_mul] at yb;omega
  rw [qa,yb] at shape
  have hh : 2 ∣ H := by rw [eq];exact dvd_mul_of_dvd_right (dvd_pow et (by decide)) _
  have ea : 2 ∣ a := dvd_mul_right _ _
  exfalso
  rcases le_total a b with l|l
  · obtain ⟨k,d,i,j,u,p',_⟩ := reduce h ap l shape
    exact pathOdd p' i j eq u (divBack p' ea hh)
  · rw [mul_comm (1+a*H)] at shape
    obtain ⟨k,d,i,j,u,p',m⟩ := reduce h bp l shape
    have v := dvd_mul_of_dvd_right hh k
    rw [←m] at v
    exact pathOdd p' i j eq u (divBack p' ((Nat.dvd_add_left ea).mp v) hh)


theorem pure {n H t : ℕ} (eq : H=3*t^2)
    (h : 2≤H) (shape : n+H^2=H^4+1)
    (oddEnd : ∀ k d i, 3≤k → d^2=k+1 → ¬2 ∣ d → 1 < i → d*U k i=3*t^2 → False)
    (wit : ∃ q, Nat.Prime q ∧ q ∣ n ∧ H ∣ q-1) : n.Prime := by
  refine Plus.gate h shape ?_ wit
  intro a k d _ hk de lt p
  have od := pathOdd p hk de eq lt
  obtain ⟨j,_,r⟩ := rep p
  have hi : 1 < j+1 := by
    by_contra! no
    rw [show j=0 by omega,show U k (0+1)=1 from rfl,mul_one] at r
    omega
  exact oddEnd k d (j+1) hk de od hi (r.symm.trans eq)
end BitRace.Sq
