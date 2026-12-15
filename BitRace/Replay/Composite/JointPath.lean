import BitRace.Replay.Composite.Twelve

/-! 用同一个输入和同一个短字同时触发最长二幂前缀和通过的主幂。 -/
namespace BitRace.Replay.Composite.ShortWord

open BitRace.Replay.Composite.Dyadic

def mult (x d : ℕ) := 2*x+d
def key (x d : ℕ) := (mult x d)^2 + (12*x^2*d+6*x*d^2+d^3)*x^3
def prod (x d : ℕ) := (mult x d)^5*x^3+8
def baseA (x d : ℕ) := mult x d*x^3

variable {x d m : ℕ}

theorem expansion (x d : ℕ) :
    x^6*prod x d+key x d = (mult x d)^2*((baseA x d)^3+baseA x d+1) ∧
    number (baseA x d) = x^6*(x^6*prod x d+key x d)+1 := by
  unfold number baseA prod key mult
  constructor <;> ring

theorem key_bound (hd : 0 < d) (hx : 32*d ≤ x) :
    key x d ≤ x^6 ∧ 4*prod x d ≤ (key x d)^2 := by
  have ht : mult x d ≤ 3*x := by unfold mult; omega
  have h₁ : 1 ≤ x := by omega
  have hl : d ≤ x := by omega
  have ha : (mult x d)^2 ≤ 9*d*x^5 := calc
    _ ≤ (3*x)^2 := Nat.pow_le_pow_left ht _
    _ = 9*1*x^2 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 9 hd)
      (Nat.pow_le_pow_right h₁ (by decide))
  have hb : 6*x*d^2 ≤ 6*x^2*d := by
    nlinarith only [Nat.mul_le_mul_left (6*x*d) hl]
  have hc : d^3 ≤ x^2*d := by
    rw [pow_succ d]
    exact Nat.mul_le_mul_right d (Nat.pow_le_pow_left hl _)
  constructor
  · unfold key
    nlinarith only [ha,Nat.mul_le_mul_right (x^3) hb,Nat.mul_le_mul_right (x^3) hc,
      Nat.mul_le_mul_right (x^5) hx,Nat.zero_le (d*x^5)]
  · have hk : 12*x^5 ≤ key x d := by
      unfold key
      nlinarith only [Nat.mul_le_mul_left (12*x^5) (show 1 ≤ d from hd),
        Nat.zero_le ((mult x d)^2),Nat.zero_le (x^4*d^2),Nat.zero_le (d^3*x^3)]
    have hp : prod x d ≤ 251*x^8 := by
      unfold prod
      nlinarith only [Nat.mul_le_mul_right (x^3) (Nat.pow_le_pow_left ht 5),
        Nat.one_le_pow 8 x h₁]
    have hs : 8*x^8 ≤ x^10 := by
      rw [show 10=8+2 by decide,pow_add,mul_comm 8]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    nlinarith only [hp,hs,Nat.pow_le_pow_left hk 2,Nat.zero_le (x^8)]

theorem nonsquare (hx : x%3 ≠ 0) (ht : 3 ∣ mult x d) :
    ¬ Roots (key x d) (prod x d) := by
  have hm : x^6%3 = 1 := by
    rw [Nat.pow_mod]
    rcases (show x%3 = 1 ∨ x%3 = 2 by omega) with h|h <;> rw [h]
  have hp : prod x d%3 = 2 := by
    rw [prod,Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_eq_zero_of_dvd ht]
    simp
  have hv : (x^6*prod x d+key x d)%3 = 0 := by
    rw [(expansion x d).1,Nat.mul_mod,Nat.pow_mod,Nat.mod_eq_zero_of_dvd ht]
    simp
  rw [Nat.add_mod,Nat.mul_mod,hm,hp] at hv
  have hs : key x d%3 = 1 := by omega
  rintro ⟨_,z,hz,_⟩
  have h := congrArg (fun a : ℕ => a%3) hz
  change (z^2+4*prod x d)%3 = (key x d)^2%3 at h
  rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.pow_mod (key x d),hp,hs] at h
  rcases (show z%3 = 0 ∨ z%3 = 1 ∨ z%3 = 2 by omega) with h₀|h₀|h₀ <;> rw [h₀] at h <;> contradiction

theorem params (m b : ℕ) [NeZero m] :
    ∃ j d : ℕ, b < j ∧ 0 < d ∧ d%2 = 1 ∧ 32*d ≤ 2^j ∧
      3 ∣ mult (2^j) d ∧ m ∣ baseA (2^j) d := by
  obtain ⟨k,l,hl,hm⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne m)
  have hl' := Nat.odd_iff.mp hl
  let d := 3*l-2
  let v := b+k+32*d+1
  let j := (3*l).totient*v
  have ht : 0 < (3*l).totient := Nat.totient_pos.mpr (by omega)
  have hj : v ≤ j := Nat.le_mul_of_pos_left v ht
  have hc : Nat.Coprime 2 (3*l) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have hx : 2^j ≡ 1 [MOD 3*l] := by
    rw [show j = (3*l).totient*v from rfl,pow_mul]
    simpa using (Nat.ModEq.pow_totient hc).pow v
  have hd : 3*l ∣ mult (2^j) d := by
    have he : mult (2^j) d ≡ 3*l [MOD 3*l] := by
      have h := (hx.mul_left 2).add_right d
      rwa [show 2*1+d=3*l by unfold d; omega] at h
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using he)
  have hw := Nat.lt_two_pow_self (n := j)
  unfold v at hj
  refine ⟨j,d,by omega,by unfold d; omega,by unfold d; omega,by omega,
    (dvd_mul_right _ _).trans hd,?_⟩
  rw [hm,mul_comm,baseA]
  exact Nat.mul_dvd_mul ((dvd_mul_left _ _).trans hd)
    ((pow_dvd_pow 2 (by omega : k ≤ j)).trans (dvd_pow_self _ (by decide)))

theorem together_high (m b : ℕ) [NeZero m] :
    ∃ a n : ℕ, b < n.size ∧ 5 ≤ a ∧ n = number a ∧
      n%2 = 1 ∧ ¬ n.Prime ∧ blocked (guard m) n = false ∧ hit n = false ∧
      (∀ K, work K n = longest K n.size) ∧ (∃ i < 2^width n.size, a = 1+i) ∧
      a^(n-1)%n = 1 ∧ orderOf (a : ZMod n) = 12 ∧ 12^3 ≤ n ∧ 2^b ∣ n-1 := by
  obtain ⟨j,d,hj,hd,hodd,hx,ht,hm⟩ := params m b
  let x := 2^j
  let a := baseA x d
  let n := number a
  have hx₀ : 32*d ≤ x := hx
  have hx₂ : x%2 = 0 := by
    unfold x
    rw [show j = j-1+1 by omega,pow_succ]
    omega
  have hx₃ : x%3 ≠ 0 := by
    intro he
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero he))
  have h0 : 0 < x := by omega
  have hw : x ≤ a := by
    have h := Nat.le_self_pow (by decide : 3 ≠ 0) x
    exact h.trans (Nat.le_mul_of_pos_left _ (by unfold mult; omega))
  have ha : 5 ≤ a := by omega
  have he : a%2 = 0 := by
    rw [show a = mult x d*x^3 from rfl,Nat.mul_mod,Nat.pow_mod,hx₂]
    simp
  have ht' : 3 ∣ a := dvd_mul_of_dvd_left ht _
  obtain ⟨_,hpow,hword,hbig,hp⟩ := short_main ha he ht'
  have hs : key x d%2 = 1 := by
    have h : mult x d%2 = 1 := by unfold mult; omega
    rw [key,Nat.add_mod,Nat.pow_mod,h,Nat.mul_mod,Nat.pow_mod x,hx₂]
    simp
  have ⟨hk,hl⟩ := key_bound hd hx₀
  have hf : x^6 = 2^(j*6-1+1) := by unfold x; rw [← pow_mul,Nat.sub_add_cancel (by omega)]
  obtain ⟨ho,hb,_,hc,hh⟩ := reach (m := 1) hf (expansion x d).2
    (by unfold prod; omega) hs hk (one_dvd _) hl
  have hm' : (number a).Coprime m := by
    have hn : m ∣ number a-1 := by
      rw [show number a-1 = a^2*(a^3+a+1) by
        unfold number
        rw [show (a^2+1)*(a^3+1)=a^2*(a^3+a+1)+1 by ring,Nat.add_sub_cancel]]
      exact dvd_mul_of_dvd_left (hm.trans (dvd_pow_self _ (by decide))) _
    apply Nat.Coprime.of_dvd_right hn
    have hs : 0 < number a := by omega
    exact Nat.coprime_self_sub_right (by omega) |>.mpr (by simp)
  have hmiss : ¬ Sparse.guard.blocks n := by
    intro h
    have hv : (guard 1).blocks n := (Screen.join_iff _ _ _).mpr (.inr h)
    change blocked (guard 1) n = false at hb
    simp [blocked,hv] at hb
  have hg : a < number a := (Nat.le_self_pow (by decide : 4 ≠ 0) a).trans_lt (big ha).1
  have hi : b < n.size := Nat.lt_size.mpr
    ((Nat.pow_lt_pow_right (by decide : 1 < 2) hj).trans (hw.trans_lt hg)).le
  refine ⟨a,n,hi,ha,rfl,ho,hp,screened ho (by omega) hm' hmiss,
    Bool.eq_false_iff.mpr (mt hh.mp (nonsquare hx₃ ht)),hc,hword,hpow,twelve ha,hbig,?_⟩
  rw [show n = x^6*(x^6*prod x d+key x d)+1 from (expansion x d).2,Nat.add_sub_cancel]
  exact dvd_mul_of_dvd_left ((pow_dvd_pow 2 hj.le).trans (dvd_pow_self x (by decide : 6 ≠ 0))) _

theorem together (m b : ℕ) [NeZero m] :
    ∃ a n : ℕ, b < n.size ∧ 5 ≤ a ∧ n = number a ∧
      n%2 = 1 ∧ ¬ n.Prime ∧ blocked (guard m) n = false ∧ hit n = false ∧
      (∀ K, work K n = longest K n.size) ∧ (∃ i < 2^width n.size, a = 1+i) ∧
      a^(n-1)%n = 1 ∧ orderOf (a : ZMod n) = 12 ∧ 12^3 ≤ n := by
  obtain ⟨a,n,hl,ha,hn,ho,hp,hb,hh,hc,hw,hu,hr,hg,_⟩ := together_high m b
  exact ⟨a,n,hl,ha,hn,ho,hp,hb,hh,hc,hw,hu,hr,hg⟩

/-- 输入、合法短字和最长漏过前缀同时存在。是否选择该字由后端另证。 -/
theorem longest_pass {K k : ℕ} [NeZero K] [NeZero m] {V : Type} [Fintype V]
    (B : Backend K (guard m) V)
    (e : Addr (Core K (Screen.Reg m × Sparse.Phase) V ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (b : ℕ) :
    ∃ n a i : ℕ, b < n.size ∧ n%2 = 1 ∧ ¬ n.Prime ∧ i < 2^width n.size ∧
      a = 1+i ∧ a^(n-1)%n = 1 ∧ orderOf (a : ZMod n) = 12 ∧ 12^3 ≤ n ∧
      ∀ c : Bits, ((plan B).plan.machine e).v n c =
        setup K n + 2 + (longest K n.size + (B.tree n).time c) := by
  obtain ⟨a,n,hl,_,_,ho,hp,hb,hh,hc,⟨i,hi,ha⟩,hu,hr,hn⟩ := together m b
  exact ⟨n,a,i,hl,ho,hp,hi,ha,hu,hr,hn,fun c => by rw [clock B e ho,hb,hc,hh]; rfl⟩

end BitRace.Replay.Composite.ShortWord
