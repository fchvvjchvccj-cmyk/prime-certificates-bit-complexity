import BitRace.EF.Criterion.LargeOrder
import BitRace.EF.Criterion.Binary

/-! 从已认证且含重数的素因子表逐个剥除多余指数。每次保留一个因子时，
    把当下的差值乘入模 n 累积量。后续指数还能继续缩小，已记入的差值仍然有效。 -/

namespace BitRace.EF.Criterion.LargeOrder

variable {n a F e c q M : ℕ} {l : List ℕ}

/-- 对 y=0 也用非负的同余代表，避免自然数减法饱和。 -/
def accumulate (n c y : ℕ) := c * (y + n - 1) % n

theorem combined (hn : 1 < n) (ha : 0 < a) :
    n.Coprime (accumulate n c (a ^ e % n)) ↔
      n.Coprime c ∧ n.Coprime (a ^ e - 1) := by
  have h₀ : a ^ e % n + n ≡ a ^ e [MOD n] := by simp [Nat.ModEq]
  have h₁ : a ^ e % n + n - 1 ≡ a ^ e - 1 [MOD n] :=
    Nat.ModEq.sub_right (by omega) (Nat.one_le_pow _ _ ha) h₀
  have h₂ : accumulate n c (a ^ e % n) ≡ c * (a ^ e - 1) [MOD n] :=
    (Nat.mod_modEq _ _).trans (h₁.mul_left c)
  rw [← Nat.coprime_mul_iff_right, Nat.coprime_comm, Nat.coprime_comm (n := n) (m := c * _)]
  exact iff_of_eq (congrArg (· = 1) h₂.gcd_eq)

/-- e 是当前总指数，F 是已保留的部分。对尚未支付的 gcd 只记录蕴含式。 -/
structure Tracks (n a e F c : ℕ) : Prop where
  unit : a ^ e ≡ 1 [MOD n]
  paid : n.Prime → n.Coprime c
  forces : n.Coprime c → ∀ d, d.Prime → d ∣ F → n.Coprime (a ^ (e / d) - 1)

theorem drop (h : Tracks n a (e * q) F c) (hf : F ∣ e)
    (ht : a ^ e ≡ 1 [MOD n]) : Tracks n a e F c := by
  refine ⟨ht,h.paid,?_⟩
  intro hc d hd hdf
  have had : e / d ∣ e * q / d := by
    rw [mul_comm e, Nat.mul_div_assoc q (hdf.trans hf)]
    exact dvd_mul_left _ _
  exact Nat.Coprime.of_dvd_right (Nat.pow_sub_one_dvd_pow_sub_one _ had) (h.forces hc d hd hdf)

theorem keep (hn : 1 < n) (ha : 0 < a) (hq : q.Prime) (h : Tracks n a (e * q) F c)
    (ht : ¬ a ^ e ≡ 1 [MOD n]) :
    Tracks n a (e * q) (F * q) (accumulate n c (a ^ e % n)) := by
  refine ⟨h.unit,?_,?_⟩
  · intro hp
    apply (combined hn ha).mpr
    refine ⟨h.paid hp, hp.coprime_iff_not_dvd.mpr ?_⟩
    intro h₀
    exact ht ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha)).mpr h₀).symm
  · intro hh d hd hdf
    obtain ⟨hc,he⟩ := (combined hn ha).mp hh
    rcases hd.dvd_mul.mp hdf with hm | hm
    · exact h.forces hc d hd hm
    · rw [(Nat.prime_dvd_prime_iff_eq hd hq).mp hm, Nat.mul_div_cancel _ hq.pos]
      exact he

/-- 每轮只保留模 n 余数。后缀的乘积可由上一轮剩余积精确除以 q 更新。 -/
def strip (n a : ℕ) : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], F, c => (F,c)
  | q :: rest, F, c =>
    let y := (Binary.compute n a (F * rest.prod)).1
    if y = 1 then strip n a rest F c
    else strip n a rest (F * q) (accumulate n c y)

theorem strip_spec (hn : 1 < n) (ha : 0 < a) (hl : ∀ q ∈ l, Nat.Prime q)
    (hi : Tracks n a (F * l.prod) F c) :
    let v := strip n a l F c
    v.1 ∣ F * l.prod ∧ Tracks n a v.1 v.1 v.2 := by
  induction l generalizing F c with
  | nil => simp [strip] at hi ⊢; exact hi
  | cons q l ih =>
    have hq := hl q List.mem_cons_self
    have hl' : ∀ d ∈ l, Nat.Prime d := fun d hd => hl d (List.mem_cons_of_mem _ hd)
    have he : F * (q::l).prod = F * l.prod * q := by rw [List.prod_cons]; ring
    rw [he] at hi
    simp only [strip, he, Binary.value]
    split
    next h =>
      have ht : a ^ (F * l.prod) ≡ 1 [MOD n] := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hn]
        exact h
      obtain ⟨hd,hr⟩ := ih hl' (drop hi (dvd_mul_right _ _) ht)
      exact ⟨hd.trans (dvd_mul_right _ _),hr⟩
    next h =>
      have ht : ¬ a ^ (F * l.prod) ≡ 1 [MOD n] := by
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hn]
      have hr := keep hn ha hq hi ht
      rw [show F * l.prod * q = F*q*l.prod by ring] at hr ⊢
      exact ih hl' hr

end BitRace.EF.Criterion.LargeOrder
