import BitRace.EF.Criterion.Decision

/-! 自适应的 Lucas 共享幂。已认证因子表允许重复的素数，左右子积不必互素。
    左边返回实际保留的阶 l，右边即可使用 a^l 和已核对的消去等式。 -/

namespace BitRace.EF.Criterion.Shared

open LargeOrder

inductive Block where
  | atom (q : ℕ)
  | fork (L R : Block)

def mass : Block → ℕ
  | .atom q => q
  | .fork L R => mass L * mass R

def valid : Block → Prop
  | .atom q => q.Prime
  | .fork L R => valid L ∧ valid R

theorem pos {T : Block} (h : valid T) : 0 < mass T := by
  induction T with
  | atom q => exact (show q.Prime from h).pos
  | fork L R ih jh => exact Nat.mul_pos (ih h.1) (jh h.2)

structure Result where
  ok : Bool
  e : ℕ
  c : ℕ
  powers : ℕ
  products : ℕ

def done : Result := ⟨true,1,1,0,0⟩
def lose (k : ℕ) : Result := ⟨false,1,1,k,0⟩

/-- 叶处 x 已经是非负标准剩余。用 x+n−1 再取模兼容非单位输入。 -/
def leaf (n x q : ℕ) (known : Bool) : Result :=
  if known then ⟨true,q,(x+n-1)%n,0,0⟩
  else
    let z := Binary.compute n x q
    if z.1 = 1 then ⟨true,q,(x+n-1)%n,z.2,0⟩ else lose z.2

def join (n c d : ℕ) (l r : Result) : Result :=
  ⟨r.ok,l.e*r.e,l.c*r.c%n,c+l.powers+d+r.powers,l.products+r.products+1⟩

/-- 右子树的已知标志来自左侧成功。左侧失败时不计算右侧的模幂。 -/
def solve (n x : ℕ) (known : Bool) : Block → Result
  | .atom q => if x = 1 then done else leaf n x q known
  | .fork L R =>
    if x = 1 then done else
    let y := Binary.compute n x (mass R)
    let l := solve n y.1 known L
    if l.ok then
      let z := Binary.compute n x l.e
      let r := solve n z.1 true R
      join n y.2 z.2 l r
    else lose (y.2+l.powers)

variable {L R : Block} {n a m d i j c : ℕ} {v w : Result} {k : Bool}

def Good (n a m : ℕ) (v : Result) : Prop :=
  v.e ∣ m ∧ (v.ok = true ↔ a^m ≡ 1 [MOD n]) ∧
    (v.ok = true → Tracks n a v.e v.e v.c)

theorem raise (h : a^d ≡ 1 [MOD n]) (hd : d ∣ m) : a^m ≡ 1 [MOD n] := by
  obtain ⟨j,rfl⟩ := hd
  rw [pow_mul]
  simpa only [one_pow] using h.pow j

theorem trivial_result (hn : 1 < n) (h : a % n = 1) (m : ℕ) : Good n a m done := by
  have he : a^1 ≡ 1 [MOD n] := by rw [pow_one, Nat.ModEq, Nat.mod_eq_of_lt hn, h]
  refine ⟨one_dvd m,⟨fun _ => raise he (one_dvd _),fun _ => rfl⟩,fun _ =>
    ⟨he,fun _ => Nat.coprime_one_right _,?_⟩⟩
  intro _ q hq hd
  exact (hq.ne_one (Nat.dvd_one.mp hd)).elim

theorem leaf_result {q : ℕ} (hn : 1 < n) (ha : 0 < a) (hq : q.Prime)
    (hne : a % n ≠ 1) (h : k = true → a^q ≡ 1 [MOD n]) :
    Good n a q (leaf n (a%n) q k) := by
  have hi (he : a^q ≡ 1 [MOD n]) : Tracks n a q q ((a%n+n-1)%n) := by
    have ht : Tracks n a (1*q) 1 1 := by
      rw [one_mul]
      refine ⟨he, fun _ => Nat.coprime_one_right _, ?_⟩
      intro _ d hd hd'
      exact (hd.ne_one (Nat.dvd_one.mp hd')).elim
    have hl : ¬ a^1 ≡ 1 [MOD n] := by rwa [pow_one, Nat.ModEq, Nat.mod_eq_of_lt hn]
    simpa only [one_mul,pow_one,accumulate] using keep hn ha hq ht hl
  have hg (he : a^q ≡ 1 [MOD n]) (c : ℕ) :
      Good n a q ⟨true,q,(a%n+n-1)%n,c,0⟩ :=
    ⟨dvd_refl _,⟨fun _ => he,fun _ => rfl⟩,fun _ => hi he⟩
  cases k
  · simp only [leaf,Bool.false_eq_true,ite_false,Binary.value,← Nat.pow_mod]
    split
    next hq' => exact hg (by rw [Nat.ModEq,Nat.mod_eq_of_lt hn,hq']) _
    next hq' =>
      have hf : ¬ a^q ≡ 1 [MOD n] := by rwa [Nat.ModEq,Nat.mod_eq_of_lt hn]
      exact ⟨one_dvd _,by simp [lose,hf],by simp [lose]⟩
  · exact hg (h rfl) _

theorem right_known (hl : Tracks n (a^d) v.e v.e v.c) :
    (a^v.e)^d ≡ 1 [MOD n] := by rw [← pow_mul, mul_comm, pow_mul]; exact hl.unit

theorem tracks_join (hl : Tracks n (a^d) v.e v.e v.c)
    (hr : Tracks n (a^v.e) w.e w.e w.c) (hd : w.e ∣ d) :
    Tracks n a (v.e*w.e) (v.e*w.e) (v.c*w.c%n) := by
  have hc : n.Coprime (v.c*w.c%n) ↔ n.Coprime v.c ∧ n.Coprime w.c := by
    rw [← Nat.coprime_mul_iff_right, Nat.coprime_comm,Nat.coprime_comm (m := v.c*w.c) (n := n)]
    exact iff_of_eq (congrArg (· = 1) (Nat.mod_modEq _ _).gcd_eq)
  refine ⟨by rw [pow_mul]; exact hr.unit,fun hp => hc.mpr ⟨hl.paid hp, hr.paid hp⟩,?_⟩
  intro h q hq hq'
  obtain ⟨cl,cr⟩ := hc.mp h
  rcases hq.dvd_mul.mp hq' with hqv | hqw
  · have hdiv : v.e*w.e/q ∣ d*(v.e/q) := by
      rw [mul_comm v.e, Nat.mul_div_assoc w.e hqv]
      exact mul_dvd_mul hd (dvd_refl _)
    have ht := hl.forces cl q hq hqv
    rw [← pow_mul] at ht
    exact Nat.Coprime.of_dvd_right (Nat.pow_sub_one_dvd_pow_sub_one _ hdiv) ht
  · rw [Nat.mul_div_assoc v.e hqw,pow_mul]
    exact hr.forces cr q hq hqw

theorem good_join (hl : Good n (a^d) m v) (hv : v.ok = true)
    (hr : Good n (a^v.e) d w) (i j : ℕ) : Good n a (m*d) (join n i j v w) := by
  have tl := hl.2.2 hv
  have hw := hr.2.1.mpr (right_known tl)
  have he : a^(m*d) ≡ 1 [MOD n] := by rw [mul_comm,pow_mul]; exact hl.2.1.mp hv
  exact ⟨mul_dvd_mul hl.1 hr.1,⟨fun _ => he,fun _ => hw⟩,
    fun _ => tracks_join tl (hr.2.2 hw) hr.1⟩

theorem solve_spec {T : Block} (hT : valid T) (hn : 1 < n) (ha : 0 < a)
    (h : k = true → a^(mass T) ≡ 1 [MOD n]) :
    Good n a (mass T) (solve n (a%n) k T) := by
  induction T generalizing a k with
  | atom q =>
    rw [solve]
    split
    next h₁ => exact trivial_result hn h₁ _
    next h₁ => exact leaf_result hn ha hT h₁ h
  | fork L R ih jh =>
    rw [solve,mass]
    split
    next h₁ => exact trivial_result hn h₁ _
    have hl := ih hT.1 (a := a^mass R) (k := k) (by positivity) (by
      intro hh
      rw [← pow_mul,mul_comm]
      exact h hh)
    simp only [Binary.value,← Nat.pow_mod]
    split
    next hv =>
      exact good_join hl hv (jh hT.2 (by positivity) (fun _ => right_known (hl.2.2 hv))) _ _
    next hv =>
      have hf : ¬ a^(mass L * mass R) ≡ 1 [MOD n] := by
        rw [mul_comm,pow_mul]
        exact fun ht => hv (hl.2.1.mpr ht)
      exact ⟨one_dvd _,by simp [lose,hf],by simp [lose]⟩

end BitRace.EF.Criterion.Shared
