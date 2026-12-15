import tools.e3.JointBound
namespace BitRace.JointGrid
set_option maxHeartbeats 1200000
theorem region {j P k l r n : ℕ} (_start : 192 ≤ j) (pp : P=2^j)
    (bound : P^5*(k^2*r*l)<2*n) (sz : (2*n)^2≤P^13) :
    (k^2*r*l)^2 < P^3 ∧
    (P*2^(j/64)<k^2*l → (r*2^(j/64))^2<P) := by
  have pos : 0<P := by rw [pp];positivity
  have e : (k^2*r*l)^2<P^3 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0≤P^10)
    rw [show P^10=(P^5)^2 by ring,← mul_pow,← pow_mul,← pow_add]
    exact (Nat.pow_lt_pow_left bound (by decide)).trans_le sz
  refine ⟨e,fun m => ?_⟩
  by_contra! h
  apply e.not_ge
  calc
    _ = P^2*P := by ring
    _ ≤ P^2*(r*2^(j/64))^2 := by gcongr
    _ = (P*2^(j/64))^2*r^2 := by ring
    _ ≤ (k^2*l)^2*r^2 := by gcongr
    _ = _ := by ring

theorem identity {P k l r s t : ℤ} (pos : P≠0) (sum : r+s=1+P*l)
    (prod : 1+P*(1+P*t)=(1+P*(1+P*k)*r)*(1+P*(1+P*k)*s)) :
    t=k+(1+P*k)*l+(1+P*k)^2*r*s := by
  apply mul_left_cancel₀ (show P^2≠0 by positivity)
  linear_combination prod+P*(1+P*k)*sum

def num (P t k r : ℤ) := t-k-(1+P*k)^2*r*(1-r)
def den (P k r : ℤ) := (1+P*k)+P*(1+P*k)^2*r
theorem transform {P k l r s t : ℤ} (sum : r+s=1+P*l)
    (eq : t=k+(1+P*k)*l+(1+P*k)^2*r*s) :
    num P t k r=den P k r*l := by
  unfold num den
  linear_combination eq+(1+P*k)^2*r*sum

theorem liftRoot {q : ℕ} {N D l : ℤ} (b : ℕ → ℤ)
    (eq : N=D*l) (root : ∑ i ∈ Finset.range (q+1), b i*l^i=0) :
    ∑ i ∈ Finset.range (q+1), b i*N^i*D^(q-i)=0 := by
  rw [← mul_zero (D^q),← root,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i≤q := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [eq,mul_pow,show D^q=D^i*D^(q-i) from by rw [← pow_add,Nat.add_sub_of_le h]]
  ring
end BitRace.JointGrid
