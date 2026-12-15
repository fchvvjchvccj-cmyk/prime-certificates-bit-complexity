import EcTail
namespace BitRace.Ec

/-- 分开标记尚需曲线证明的局部输入。 -/
def Local (n : ℕ) (k : ℤ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ n → ∃ a b c d : ℤ,
    nr (1+k*a) (k*b)=q ∧ nr (1+k*c) (k*d)=↑(n/q)

theorem finish {n : ℕ} {k : ℤ} (hn : 1<n) (hk : 1≤k) (cm : Local n k)
    (size : (n : ℤ) < (k-1)^4) : n.Prime := by
  obtain ⟨q,p,d⟩ := Nat.exists_prime_and_dvd hn.ne'
  obtain ⟨i,j,u,v,e,f⟩ := cm q p d
  have eq : q*(n/q)=n := Nat.mul_div_cancel' d
  have x : i≠0 ∨ j≠0 := by
    by_contra! s
    rw [s.1,s.2] at e
    norm_num [nr] at e
    have := p.one_lt
    omega
  by_cases s : u=0 ∧ v=0
  · rw [s.1,s.2] at f
    norm_num [nr] at f
    have g : n/q=1 := by omega
    rw [g,mul_one] at eq
    exact eq ▸ p
  · push Not at s
    exact (direct i j u v k n hk x (or_iff_not_imp_left.mpr (by simpa using s)) (by
      rw [e,f];exact_mod_cast eq) size).elim

theorem target {R : Type*} [CommRing R] [IsDomain R] (x z : R)
    (h : dx x z + dz x z = 0) : x^2+20*x*z-8*z^2=0 := by
  rw [plusD] at h
  simpa using h

theorem forward {R : Type*} [CommRing R] (x z : R)
    (h : x^2+20*x*z-8*z^2=0) : dx x z + dz x z = 0 := by
  rw [plusD,h]
  ring

theorem reflect {R : Type*} [CommRing R] (x y k : R) :
    (1+k*x)*(1+k*y)=1+k*(x+y+k*x*y) ∧
    (x+y)^2-4*(x*y)=(x-y)^2 := by constructor <;> ring

end BitRace.Ec
