import RaceBridgeBand
import Mathlib.Data.Nat.Prime.Basic

/-! 互补因子的差可以为负。较小的乘子决定三次方程取哪一个符号的根。 -/
namespace BitRace.Bridge

variable {A R T D Q U e z k M i j : ℤ}

def Pair (A R T : ℤ) : Prop :=
  ∃ i j k : ℤ, 0 < i ∧ 0 < j ∧ j-i = R+A*k ∧ i*j+k = T

def Root (A T Q U e M z : ℤ) : Prop :=
  Q*z^3+e*z^2+(A*M-Q*T-U)*z+M = 0

/-- 末项检查乘积为正，避免把整数伪根计为分解。 -/
def Hit (A R T D Q U e : ℤ) : Prop :=
  (∃ k i : ℤ, -2 ≤ k ∧ k ≤ 1 ∧ 0 < i ∧ 0 < i+R+A*k ∧
    i^2+(R+A*k)*i+k-T = 0) ∨
  (∃ M : ℤ, Band A T D Q M ∧ ∃ z : ℤ, z ≠ 0 ∧ 2*|z| ≤ D ∧ Root A T Q U e M z ∧
    ∃ k : ℤ, M = z*(U+Q*k) ∧ (2 ≤ k ∨ k ≤ -3) ∧ 0 < z*(z+R+A*k))

private theorem bound (s : Scale A R T D) (hx : 0 < i) (hc : 2 ≤ k)
    (low : k*i*(A-1) ≤ T) : 2*i ≤ D ∧ k ≤ D := by
  have lt : k*i < D+1 :=
    lt_of_mul_lt_mul_right (low.trans_lt (sizeBound s)) (by linarith only [s.large])
  have a := mul_le_mul_of_nonneg_right hc hx.le
  have b := mul_le_mul_of_nonneg_left (show 1 ≤ i by omega) (by omega : 0 ≤ k)
  omega

private theorem late (s : Scale A R T D) (a : Near A R D Q U e)
    (dir : 2 ≤ k ∨ k ≤ -3) (hz : 2*|z| ≤ D) (hk : |k| ≤ D+1)
    (p : 0 < z*(z+R+A*k)) (t : z*(z+R+A*k)+k = T) : Hit A R T D Q U e := by
  let M := z*(U+Q*k)
  have eq : A*M-Q*T = -Q*z^2-e*z-Q*k := by
    unfold M
    rw [← t]
    linarith only [congrArg (fun b : ℤ => b*z) a.balance]
  have nz : z ≠ 0 := by intro h; rw [h,zero_mul] at p; omega
  refine Or.inr ⟨M,capture s a hz hk eq,z,nz,hz,?_,k,rfl,dir,p⟩
  unfold Root
  linarith only [congrArg (fun b : ℤ => b*z) eq, show M = z*(U+Q*k) from rfl]

theorem forward (s : Scale A R T D) (a : Near A R D Q U e)
    (h : Pair A R T) : Hit A R T D Q U e := by
  obtain ⟨i,j,k,hi,hj,r,t⟩ := h
  by_cases f : 2 ≤ k
  · have low : k*i*(A-1) ≤ T := by
      linarith only [t,congrArg (fun b : ℤ => b*i) r,sq_nonneg i,
        mul_nonneg hi.le s.rem,mul_pos (show 0 < k by omega) hi,f]
    obtain ⟨b,c⟩ := bound s hi f low
    have g : i+R+A*k = j := by linarith only [r]
    exact late s a (.inl f) (z:=i) (by rwa [abs_of_pos hi])
      (by rw [abs_of_pos (show 0 < k by omega)];omega)
      (by rw [g];exact mul_pos hi hj) (by rwa [g])
  by_cases l : k ≤ -3
  · have low : (-k-1)*j*(A-1) ≤ T := by
      have w := mul_le_mul_of_nonneg_right (show 2 ≤ -k-1 by omega)
        (show 0 ≤ j-1 by omega)
      linarith only [t,congrArg (fun b : ℤ => b*j) r,w,mul_pos (sub_pos.mpr s.small) hj,
        mul_le_mul_of_nonneg_right (show 1 ≤ j by omega) hj.le,hj]
    obtain ⟨b,c⟩ := bound s hj (by omega : 2 ≤ -k-1) low
    have g : -j+R+A*k = -i := by linarith only [r]
    exact late s a (.inr l) (z:=-j) (by rwa [abs_neg,abs_of_pos hj])
      (by rw [abs_of_neg (show k < 0 by omega)];omega)
      (by rw [g,neg_mul_neg];exact mul_pos hj hi) (by rwa [g,neg_mul_neg,mul_comm j i])
  exact Or.inl ⟨k,i,by omega,by omega,hi,by linarith only [r,hj],
    by linarith only [t,congrArg (fun b : ℤ => b*i) r]⟩

theorem reverse (a : Near A R D Q U e) (hit : Hit A R T D Q U e) : Pair A R T := by
  rcases hit with ⟨k,i,_,_,hi,hj,eq⟩ | ⟨M,_,z,nz,_,root,k,m,_,p⟩
  · exact ⟨i,i+R+A*k,k,hi,hj,by ring,by linarith only [eq]⟩
  unfold Root at root
  rw [m] at root
  have t : z*(z+R+A*k)+k = T := by
    apply mul_left_cancel₀ (mul_ne_zero a.pos.ne' nz)
    linarith only [root,congrArg (fun b : ℤ => b*z^2) a.balance]
  rcases Int.mul_pos_iff.mp p with ⟨hi,hj⟩|⟨hj,hi⟩
  · exact ⟨z,z+R+A*k,k,hi,hj,by ring,t⟩
  exact ⟨-(z+R+A*k),-z,k,neg_pos.mpr hi,neg_pos.mpr hj,by ring,
    by rwa [neg_mul_neg,mul_comm _ z]⟩

theorem criterion (s : Scale A R T D) (a : Near A R D Q U e) :
    Pair A R T ↔ Hit A R T D Q U e := ⟨forward s a,reverse a⟩

variable {n : ℕ}

private theorem fromFactors {x y : ℤ} (s : Scale A R T D)
    (hx : 1 < x) (hy : 1 < y) (mul : x*y+1 = A*(R+A*T))
    (dx : A ∣ x-1) (dy : A ∣ y+1) : Pair A R T := by
  obtain ⟨i,xi⟩ := dx
  obtain ⟨j,yj⟩ := dy
  have ha : 0 < A := by linarith only [s.large]
  have hi : 0 < i := pos_of_mul_pos_right (by linarith only [xi,hx] : 0 < A*i) ha.le
  have hj : 0 < j := pos_of_mul_pos_right (by linarith only [yj,hy] : 0 < A*j) ha.le
  rw [show x = 1+A*i by linarith only [xi], show y = A*j-1 by linarith only [yj]] at mul
  refine ⟨i,j,T-i*j,hi,hj,?_,by ring⟩
  apply mul_left_cancel₀ ha.ne'
  linarith only [mul]

private theorem fromPair (s : Scale A R T D) (eq : (n : ℤ)+1 = A*(R+A*T))
    (h : Pair A R T) : ¬n.Prime := by
  obtain ⟨i,j,k,hi,hj,r,t⟩ := h
  have x : 1 < 1+A*i := by
    have ha : 0 < A := by linarith only [s.large]
    linarith only [mul_pos ha hi]
  have y : 1 < A*j-1 := by
    linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ j by omega)
      (show 0 ≤ A by linarith only [s.large]),s.large]
  have p : (n : ℤ) = (1+A*i)*(A*j-1) := by
    linarith only [eq,congrArg (fun b : ℤ => A*b) r,congrArg (fun b : ℤ => A^2*b) t]
  have lt : 1+A*i < (n : ℤ) := by
    rw [p]
    exact lt_mul_of_one_lt_right (by omega) y
  have d : (1+A*i).toNat ∣ n := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ 1+A*i)]
    exact ⟨_,p⟩
  intro pr
  have := (Nat.prime_def_lt.mp pr).2 _ (by omega : (1+A*i).toNat < n) d
  omega

/-- 只要求存在一个具有指定方向的真实素因子，不要求 n 平方自由。 -/
theorem prime_iff (s : Scale A R T D) (a : Near A R D Q U e)
    (eq : (n : ℤ)+1 = A*(R+A*T)) (big : 1 < n)
    (support : ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ (A ∣ (r : ℤ)-1 ∨ A ∣ (r : ℤ)+1)) :
    n.Prime ↔ ¬Hit A R T D Q U e := by
  rw [← criterion s a]
  refine ⟨fun pr h => fromPair s eq h pr, ?_⟩
  intro no
  by_contra bad
  obtain ⟨r,pr,d,dir⟩ := support
  obtain ⟨v,prod⟩ := d
  have h : 1 < (r : ℤ) := by have := pr.one_lt; omega
  have hv : 1 < (v : ℤ) := by
    by_contra! u
    have l : v = 0 ∨ v = 1 := by omega
    rcases l with b|b
    · rw [b,mul_zero] at prod;omega
    rw [b,mul_one] at prod
    exact bad (prod.symm ▸ pr)
  have mul : (r : ℤ)*v+1 = A*(R+A*T) := by rw [←eq,prod,Int.natCast_mul]
  apply no
  rcases dir with ⟨i,f⟩|⟨j,f⟩
  · apply fromFactors s h hv mul ⟨i,f⟩
    exact ⟨R+A*T-i*v,by linarith only [mul,congrArg (fun b : ℤ => b*v) f]⟩
  apply fromFactors s hv h (by rw [mul_comm];exact mul) _ ⟨j,f⟩
  exact ⟨j*v-(R+A*T),by linarith only [mul,congrArg (fun b : ℤ => b*v) f]⟩

#print axioms unique
#print axioms criterion
#print axioms prime_iff

end BitRace.Bridge
