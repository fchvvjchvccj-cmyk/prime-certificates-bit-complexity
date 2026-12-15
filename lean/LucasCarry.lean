import LucasDigit
/-! 在较小的精确模数上枚举判别式进位。无需阶达到短商阈值。 -/
namespace LucasCarry
open BitRace.CubicGate
variable {n m A B p q : ℕ}

def Covers (n m A B s : ℕ) :=
  ∀ k ≤ (A+B)*n / m^3, clear n A B (s % m^2+k*m^2)

/-- 奇数因子给出唯一奇偶类，乘积约束还能把系数和改为最大值。 -/
theorem screen {s k : ℕ} (odd : Odd n) (mo : Odd m)
    (eq : n=p*q) (dx : m < p) (dy : m < q)
    (h : A*p+B*q=s%m^2+k*m^2) :
    k*m^3 ≤ max A B*(n+m^2) ∧ (s%m^2+k)%2=(A+B)%2 := by
  obtain ⟨ox,oy⟩ := Nat.odd_mul.mp (eq ▸ odd : Odd (p*q))
  constructor
  · have e : m*(p+q) ≤ n+m^2 := by rw [eq]; nlinarith
    have f : A*p+B*q ≤ max A B*(p+q) := by
      rw [mul_add]; exact Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _))
        (Nat.mul_le_mul_right _ (le_max_right _ _))
    calc
      k*m^3 ≤ m*(A*p+B*q) := by rw [h]; nlinarith [Nat.zero_le (m*(s%m^2))]
      _ ≤ m*(max A B*(p+q)) := Nat.mul_le_mul_left _ f
      _ = max A B*(m*(p+q)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ e
  · have rel := congrArg (· % 2) h
    rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod B,Nat.odd_iff.mp ox,Nat.odd_iff.mp oy,
      mul_one,mul_one,← Nat.add_mod,Nat.add_mod (s%m^2),Nat.mul_mod k,
      Nat.pow_mod,Nat.odd_iff.mp mo,one_pow] at rel
    rw [Nat.add_mod,Nat.add_mod A]
    simpa using rel.symm

theorem exclude {s : ℕ} (fac : n=p*q) (hp : m < p) (hq : m < q) (hm : 1 < m)
    (rel : A*p+B*q ≡ s [MOD m^2]) (tests : Covers n m A B s) : False := by
  let k := (A*p+B*q)/m^2
  have r : A*p+B*q=s%m^2+k*m^2 := by
    rw [← show (A*p+B*q)%m^2=s%m^2 from rel,mul_comm k]
    exact (Nat.mod_add_div _ _).symm
  have hi : k*m^3 ≤ (A+B)*n := by
    have t : m*(A*p+B*q) ≤ (A+B)*n := by
      rw [fac,add_mul]
      have a := Nat.mul_le_mul_left A (Nat.mul_le_mul_left p hq.le)
      have b := Nat.mul_le_mul_left B (Nat.mul_le_mul_right q hp.le)
      nlinarith
    rw [r] at t
    nlinarith [Nat.zero_le (m*(s%m^2))]
  exact tests k ((Nat.le_div_iff_mul_le (by positivity)).mpr hi) p q
    (by omega) (by omega) fac r

theorem off (e : n=p*q) (hp : m < p) (hq : m < q) (hm : 1 < m)
    (hr : B*n ≡ A [MOD m]) (h : p ≡ 1 [MOD m])
    (test : Covers n m A B (A+B*n)) : False := by
  have eq : B*q ≡ A [MOD m] := by
    rw [e] at hr
    exact (show B*q ≡ B*(p*q) [MOD m] by simpa using
      ((h.symm.mul_right q).mul_left B)).trans hr
  apply exclude e hp hq hm _ test
  rw [e]
  exact lift h eq

theorem sound (hn : 1<n) (hm : 1 < m) (hc : n.Coprime m) (h3 : n^3 ≡ 1 [MOD m])
    (hr : B*n ≡ A [MOD m]) (tiny : ¬ n%m ∣ n) (tiny' : ¬ n^2%m ∣ n)
    (v : ℕ) (hi : v*n^2 ≡ 1 [MOD m^2]) (test : Covers n m A B (A+B*n))
    (other : Covers n m 1 1 (v*(n+(n^2)^2)))
    (wit : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ orbit n m p) : n.Prime := by
  obtain ⟨p,pr,⟨q,e⟩,hor⟩ := wit
  have qq := Nat.pos_of_mul_pos_left (show 0<p*q by omega)
  by_cases one : q=1
  · rwa [e,one,mul_one]
  have hp := wide hm pr.one_lt (show p ∣ n from ⟨q,e⟩) hc hor tiny tiny'
  have eq : n=q*p := by rw [e,mul_comm]
  have alt := partner e hc h3 hor
  have qo : orbit n m q := by
    rcases alt with u|u|u
    · right; left; rw [e]; simpa using u.symm.mul_right q
    · exact .inl u
    exact .inr (.inr u.2)
  have hq := wide hm (show 1<q by omega) (show q ∣ n from ⟨p,eq⟩) hc qo tiny tiny'
  exfalso
  rcases alt with u|u|u
  · exact off e hp hq hm hr u test
  · exact off eq hq hp hm hr u test
  have z := (diagonal u.1 u.2).mul_left v
  rw [← e,← mul_assoc] at z
  have z' := (hi.symm.mul_right (p+q)).trans z
  apply exclude e hp hq hm _ other
  simpa only [one_mul] using z'

end LucasCarry
