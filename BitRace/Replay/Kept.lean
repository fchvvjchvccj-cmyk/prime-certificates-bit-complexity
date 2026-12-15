import BitRace.Replay.LongRequest

/-! 一次认证过且已被保留的因子，以后再遇到时可跳过整次检查。
    总指数允许继续缩小，不要求先前的模幂余数仍然相同。 -/

namespace BitRace.ShortOrder.Prefix.Memo

open EF.Criterion EF.Criterion.LargeOrder

variable {auth save : ℕ → Bool} {n a c e q d s : ℕ} {keys : List ℕ}

/-- 键只记录已保留的因子。实际余数和中间指数不需要保存在键表内。 -/
def Known (auth : ℕ → Bool) (n a e c : ℕ) (keys : List ℕ) : Prop :=
  ∀ q ∈ keys, auth q = true ∧ ∀ j : ℕ, j*q ∣ e →
    (¬ a^j ≡ 1 [MOD n]) ∧ (n.Coprime c → n.Coprime (a^j-1))

theorem empty (auth : ℕ → Bool) (n a e c : ℕ) : Known auth n a e c [] := by
  simp [Known]

theorem Known.lower (h : Known auth n a e c keys) (hd : d ∣ e) :
    Known auth n a d c keys :=
  fun q hq => ⟨(h q hq).1,fun j hj => (h q hq).2 j (hj.trans hd)⟩

def record (save : ℕ → Bool) (q : ℕ) (keys : List ℕ) :=
  if save q then q::keys else keys

theorem Known.insert (h : Known auth n a e c keys) (hn : 1 < n) (ha : 0 < a)
    (hq : 2 ≤ q) (eq : d*q = e) (hc : auth q = true) (neq : a^d%n ≠ 1) :
    Known auth n a e (accumulate n c (a^d%n)) (record save q keys) := by
  have old : Known auth n a e (accumulate n c (a^d%n)) keys := by
    intro s hs
    obtain ⟨ok,paid⟩ := h s hs
    exact ⟨ok,fun j hj => ⟨(paid j hj).1,fun g =>
      (paid j hj).2 ((combined hn ha).mp g).1⟩⟩
  unfold record
  split
  case isFalse => exact old
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hv
  · refine ⟨hc,fun j hj => ?_⟩
    rw [← eq] at hj
    have hd := (Nat.mul_dvd_mul_iff_right (by omega : 0 < v)).mp hj
    refine ⟨fun unit => ?_,fun g => Nat.Coprime.of_dvd_right
      (Nat.pow_sub_one_dvd_pow_sub_one _ hd) ((combined hn ha).mp g).2⟩
    exact neq (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hn] using Shared.raise unit hd)
  · exact old v hv

theorem Known.hit (h : Known auth n a e c keys) (hn : 1 < n)
    (hq : q ∈ keys) (hd : q ∣ e) :
    auth q = true ∧ a^(e/q)%n ≠ 1 ∧ (n.Coprime c → n.Coprime (a^(e/q)-1)) := by
  obtain ⟨hx,hy⟩ := h q hq
  have he := hy (e/q) (dvd_of_eq (Nat.div_mul_cancel hd))
  exact ⟨hx,fun eq => he.1 (by rw [Nat.ModEq,Nat.mod_eq_of_lt hn,eq]),he.2⟩

/-- 两份报告保持决定、互素检查次数和所有实际等于 1 的消去幂。
    被删去的请求中每个幂恰好对应一次认证。最终 gcd 的输入数可以改变。 -/
structure Refines (n a : ℕ) (fast slow : Report) : Prop where
  same : fast.yes = slow.yes
  last : fast.gcd.isSome = slow.gcd.isSome
  fewer : fast.powers.Sublist slow.powers
  certs : fast.certify.Sublist slow.certify
  balance : fast.powers.length + slow.certify.length = slow.powers.length + fast.certify.length
  units : ∀ d ∈ slow.powers, a^d ≡ 1 [MOD n] → d ∈ fast.powers

variable {x y : Report}

theorem identical (n a : ℕ) (x : Report) : Refines n a x x :=
  ⟨rfl,rfl,List.Sublist.refl _,List.Sublist.refl _,rfl,fun _ h _ => h⟩

theorem Refines.check (h : Refines n a x y) (q : ℕ) :
    Refines n a (withCheck q x) (withCheck q y) :=
  ⟨h.same,h.last,h.fewer,h.certs.cons_cons q,by
    simp only [withCheck,List.length_cons]; have := h.balance; omega,h.units⟩

theorem Refines.power (h : Refines n a x y) (d : ℕ) :
    Refines n a (withPower d x) (withPower d y) := by
  refine ⟨h.same,h.last,h.fewer.cons_cons d,h.certs,?_,?_⟩
  · simp only [withPower,List.length_cons]; have := h.balance; omega
  intro j hj eq
  rcases List.mem_cons.mp hj with rfl|h'
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h.units _ h' eq)

theorem Refines.skip (h : Refines n a x y) (q : ℕ) (hne : ¬ a^d ≡ 1 [MOD n]) :
    Refines n a x (withPower d (withCheck q y)) := by
  refine ⟨h.same,h.last,h.fewer.cons d,h.certs.cons q,?_,?_⟩
  · simp only [withPower,withCheck,List.length_cons]; have := h.balance; omega
  intro j hj eq
  rcases List.mem_cons.mp hj with rfl|h'
  · contradiction
  · exact h.units _ h' eq

theorem finish_eq {seen : Bool} (h : n.Coprime c ↔ n.Coprime s) :
    Refines n a (finish n a e c seen) (finish n a e s seen) := by
  have hp : Refines n a (pay n c) (pay n s) :=
    ⟨by simp only [pay,h],rfl,List.Sublist.refl _,List.Sublist.refl _,rfl,fun _ h _ => h⟩
  cases seen
  · simp only [finish,Bool.false_eq_true,ite_false]
    split
    · exact hp.power _
    · exact identical _ _ _
  · exact hp

end BitRace.ShortOrder.Prefix.Memo
