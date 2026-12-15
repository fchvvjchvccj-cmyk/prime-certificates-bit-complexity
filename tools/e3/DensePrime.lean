import tools.e3.MoreScreens

/-! 同一位长和余数类中有足够多的素数，可避开小间距、大公因子和过高赋值。 -/
namespace BitRace.Replay.Composite.Semiprime

open Finset Classical
noncomputable section
variable {t p N : ℕ}

private theorem growth (ht : 32 ≤ t) : 10000*t^2 < 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ 2 t]; nlinarith

theorem prime_mass (ht : 32 ≤ t) :
    1000*t*2^(9*t) < (Nat.primesLE (2^(10*t))).card := by
  have h : 4 ≤ 2^(10*t) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 2 ≤ 10*t)
  have hc := Chebyshev.pi_ge_of_four_le h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  push_cast at hc
  rw [Real.log_pow] at hc
  have hp : (0:ℝ) < ↑(10*t : ℕ) := by positivity
  rw [div_le_iff₀ (mul_pos hp hl),← mul_assoc] at hc
  have hh := le_of_mul_le_mul_right hc hl
  have hh' : 2^(10*t) ≤ (2^(10*t)).primeCounting * (10*t) := by exact_mod_cast hh
  have he : 2^(9*t)*2^t = 2^(10*t) := by rw [← pow_add]; congr 1; omega
  have hs := Nat.mul_lt_mul_of_pos_left (growth ht) (show 0 < 2^(9*t) by positivity)
  rw [he] at hs
  rw [Nat.primesLE_card_eq_primeCounting]
  apply Nat.lt_of_mul_lt_mul_right (a := 10*t)
  nlinarith only [hs,hh']

def bin (p : ℕ) := (p.size,p%12)

theorem crowd (ht : 32 ≤ t) :
    ∃ A : Finset ℕ, 8*2^(9*t) < A.card ∧
      (∀ x ∈ A, x.Prime ∧ x ≤ 2^(10*t)) ∧ ∀ x ∈ A, ∀ y ∈ A, bin x = bin y := by
  let S := Nat.primesLE (2^(10*t))
  by_contra! no
  have cap : ∀ b ∈ S.image bin, (S.filter (fun x => bin x = b)).card ≤ 8*2^(9*t) := by
    intro b _
    by_contra! h
    have hn := no _ h (fun x hx => (Nat.mem_primesLE.mp (mem_filter.mp hx).1).symm)
    obtain ⟨x,hx,y,hy,ne⟩ := hn
    exact ne ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have bounds : (S.image bin).card ≤ (10*t+2)*12 := by
    have sub : S.image bin ⊆ range (10*t+2) ×ˢ range 12 := by
      intro b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      have he := (Nat.mem_primesLE.mp hx).1
      have hv := Nat.size_le.mpr (he.trans_lt
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 10*t < 10*t+1)))
      exact mem_product.mpr ⟨mem_range.mpr (by show x.size < _; omega),
        mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    simpa using card_le_card sub
  have low := prime_mass ht
  have high := (S.card_le_mul_card_image _ cap).trans (Nat.mul_le_mul_left _ bounds)
  change 1000*t*2^(9*t) < S.card at low
  have hh := Nat.mul_le_mul_right (2^(9*t)) (show 8*((10*t+2)*12) ≤ 1000*t by omega)
  nlinarith only [low,high,hh]

variable {A : Finset ℕ}

private def bigGcd (p x : ℕ) := Nat.gcd (p-1) (x-1)
private def code (p x : ℕ) := ((p-1)/bigGcd p x,(x-1)/bigGcd p x)

private theorem code_eq (p x : ℕ) :
    bigGcd p x*(code p x).1 = p-1 ∧ bigGcd p x*(code p x).2 = x-1 :=
  ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)⟩

private theorem gcd_cap (hp : 1 < p) (hu : p ≤ 2^(10*t))
    (ha : ∀ x ∈ A, 1 < x ∧ x ≤ 2^(10*t)) :
    (A.filter (fun x => 2^(6*t) ≤ bigGcd p x)).card ≤ 2^(9*t) := by
  have bound : (range (2^(4*t)) ×ˢ range (2^(4*t))).card ≤ 2^(9*t) := by
    rw [card_product,card_range,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply le_trans _ bound
  apply card_le_card_of_injOn (code p)
  · intro x hx
    obtain ⟨hm,hl⟩ := mem_filter.mp hx
    obtain ⟨hx',hx''⟩ := ha _ hm
    obtain ⟨h₁,h₂⟩ := code_eq p x
    have e : 2^(6*t)*2^(4*t) = 2^(10*t) := by rw [← pow_add]; congr 1; omega
    rw [SetLike.mem_coe,mem_product,mem_range,mem_range]
    constructor
    · by_contra! h
      have := Nat.mul_le_mul hl h
      omega
    · by_contra! h
      have := Nat.mul_le_mul hl h
      omega
  · intro x hx y hy eq
    have hx' := (ha x (mem_filter.mp hx).1).1
    have hy' := (ha y (mem_filter.mp hy).1).1
    obtain ⟨h₁,h₂⟩ := code_eq p x
    obtain ⟨h₃,h₄⟩ := code_eq p y
    rw [eq] at h₁ h₂
    have hv : 0 < (code p y).1 := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,mul_zero] at h₃
      omega
    have hg := Nat.eq_of_mul_eq_mul_right hv (h₁.trans h₃.symm)
    rw [hg,h₄] at h₂
    omega

private theorem mod_cap {D : ℕ} (hc : D.Coprime p) (hd : 2^t ≤ D)
    (ha : ∀ x ∈ A, x ≤ 2^(10*t)) :
    (A.filter (fun x => p*x ≡ 1 [MOD D])).card ≤ 2^(9*t)+1 := by
  rw [← card_range (2^(9*t)+1)]
  apply card_le_card_of_injOn (fun x => x/D)
  · intro x hx
    have hv := ha x (mem_filter.mp hx).1
    have he : 2^(10*t) = 2^t*2^(9*t) := by rw [← pow_add]; congr 1; omega
    have hh := (hv.trans he.le).trans (Nat.mul_le_mul_right _ hd)
    have ht := Nat.mul_div_le x D
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_of_mul_le_mul_left (ht.trans hh) (lt_of_lt_of_le (by positivity) hd)))
  · intro x hx y hy eq
    have hs := Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    rw [Nat.ModEq] at hs
    have := Nat.div_add_mod x D
    change x/D = y/D at eq
    rw [eq,hs,Nat.div_add_mod] at this
    exact this.symm

structure Balanced (t p q : ℕ) : Prop where
  start : 32 ≤ t
  larger : p.Prime
  smaller : q.Prime
  upper : p ≤ 2^(10*t)
  lower : 2^(9*t) < q
  gap : 2^(9*t) < p-q
  length : p.size = q.size
  residue : p%12 = q%12
  common : Nat.gcd (p-1) (q-1) < 2^(6*t)
  two : ¬ p*q ≡ 1 [MOD 2^t]
  three : ¬ p*q ≡ 1 [MOD 3^t]

theorem balanced (ht : 32 ≤ t) : ∃ p q, Balanced t p q := by
  obtain ⟨S,hc,hp,hb⟩ := crowd ht
  let B := 2^(9*t)
  have hl : 4 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 2 ≤ 9*t)
  change 8*B < S.card at hc
  have hs : S.Nonempty := card_pos.mp (by omega)
  let p := S.max' hs
  have hm : p ∈ S := S.max'_mem hs
  have hmax (x) (hx : x ∈ S) : x ≤ p := le_max' S x hx
  have high : B < p := by
    have hu : S ⊆ range (p+1) := fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hmax x hx))
    have := card_le_card hu
    rw [card_range] at this
    omega
  have cop (k : ℕ) (hk : 0 < k) (hu : k ≤ 3) : (k^t).Coprime p :=
    ((hp p hm).1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))).symm.pow_left _
  let L := S.filter (fun x => x ≤ B)
  let R := S.filter (fun x => p-x ≤ B)
  let G := S.filter (fun x => 2^(6*t) ≤ bigGcd p x)
  let U := S.filter (fun x => p*x ≡ 1 [MOD 2^t])
  let V := S.filter (fun x => p*x ≡ 1 [MOD 3^t])
  have l : L.card ≤ B+1 := by
    rw [← card_range (B+1)]
    exact card_le_card fun _ hx => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
  have r : R.card ≤ B+1 := by
    rw [← card_range (B+1)]
    apply card_le_card_of_injOn (fun x => p-x)
    · exact fun _ hx => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
    · intro x hx y hy eq
      have := hmax x (mem_filter.mp hx).1
      have := hmax y (mem_filter.mp hy).1
      change p-x = p-y at eq
      omega
  have g : G.card ≤ B := gcd_cap (hp p hm).1.one_lt (hp p hm).2
    (fun x hx => ⟨(hp x hx).1.one_lt,(hp x hx).2⟩)
  have u : U.card ≤ B+1 := mod_cap (cop 2 (by decide) (by decide)) le_rfl
    (fun x hx => (hp x hx).2)
  have v : V.card ≤ B+1 := mod_cap (cop 3 (by decide) le_rfl)
    (Nat.pow_le_pow_left (by decide) t) (fun x hx => (hp x hx).2)
  have no : ¬ S ⊆ L ∪ R ∪ G ∪ U ∪ V := by
    intro cover
    have := card_le_card cover
    have := card_union_le L R
    have := card_union_le (L ∪ R) G
    have := card_union_le (L ∪ R ∪ G) U
    have := card_union_le (L ∪ R ∪ G ∪ U) V
    omega
  obtain ⟨q,hq,ne⟩ := not_subset.mp no
  simp only [L,R,G,U,V,mem_union,mem_filter,hq,true_and,not_or,not_le] at ne
  have eq := hb p hm q hq
  obtain ⟨⟨⟨⟨low,gap⟩,common⟩,two⟩,three⟩ := ne
  exact ⟨p,q,ht,(hp p hm).1,(hp q hq).1,(hp p hm).2,low,gap,
    congrArg Prod.fst eq,congrArg Prod.snd eq,common,two,three⟩

end
end BitRace.Replay.Composite.Semiprime
