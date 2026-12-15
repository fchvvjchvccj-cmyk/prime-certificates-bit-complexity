import BitRace.Replay.StretchPairedRewire

/-!
A truncated dyadic label. The other labels need not share a factor or
a seed. For the dyadic test alone, an actual nonzero difference and the
top equation give a single visible prime via the geometric annihilator.
A principal unit cannot fake visibility since the drop divides n-1.
Only this prime pays the extra valuation. Each other prime pays one bit.
The remaining top labels and the arithmetic service are not removed.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Sixteenth

open Finset

variable {n p t k F m : ℕ}

theorem layer (pos : 0<m) (top : m ∣ 2^k*(2^t*F)) (miss : ¬m ∣ 2^t*F) :
    2^(t+1) ∣ m := by
  obtain ⟨s,u,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  have du : u ∣ F := by
    rw [e,← mul_assoc,← pow_add] at top
    exact ((Nat.coprime_two_left.mpr odd).symm.pow_right (k+t)).dvd_of_dvd_mul_left
      ((dvd_mul_left u (2^s)).trans top)
  have lt : t<s := by
    by_contra! h
    apply miss
    rw [e]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 h) du
  rw [e]
  exact (Nat.pow_dvd_pow 2 lt).trans (dvd_mul_right _ _)

theorem tagged (big : 1<n) (d : 2^k ∣ n-1) (eq : (n-1)/2^k=2^t*F)
    {a : ZMod n} (top : a^(n-1)=1) (miss : a^((n-1)/2^k) ≠ 1) :
    ∃ p ∈ n.primeFactors, 2^(t+1) ∣ p-1 := by
  obtain ⟨p,pr,dn,focus⟩ := Direct.focus (by omega : 0<n) (sub_ne_zero.mpr miss)
  let : Fact p.Prime := ⟨pr⟩
  let x := ZMod.castHom dn (ZMod p) a
  have seen : x^((n-1)/2^k) ≠ 1 := Direct.visible big pr focus d top (dvd_refl _)
  have high : x^(n-1)=1 := by unfold x; rw [← map_pow,top,map_one]
  have nz : x ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega : n-1 ≠ 0)] at high
    exact zero_ne_one high
  have size := ZMod.orderOf_dvd_card_sub_one nz
  have pos := Nat.pos_of_dvd_of_pos size (Nat.sub_pos_of_lt pr.one_lt)
  refine ⟨p,pr.mem_primeFactors dn (by omega),dvd_trans (layer (k := k) (F := F) pos ?_ ?_) size⟩
  · rw [← eq,Nat.mul_div_cancel' d]
    exact orderOf_dvd_of_pow_eq_one high
  · rw [← eq,orderOf_dvd_iff_pow_eq_one]
    exact seen

theorem counted (cp : n.Coprime 210) (hp : p ∈ n.primeFactors) (tag : 2^(t+1) ∣ p-1) :
    2^(t+n.primeFactors.card) ∣ n.totient := by
  let R := n.primeFactors.erase p
  have rest : 2^R.card ∣ ∏ s ∈ R, (s-1) := by
    have a := prod_dvd_prod_of_dvd (s := R) (fun _ => 2) (fun s => s-1) (by
      intro s h
      have mem := (mem_erase.mp h).2
      have high := OddWheel.wheel cp mem
      have := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors mem).odd_of_ne_two (by omega))
      omega)
    rw [prod_const] at a
    exact a
  have count : R.card + 1 = n.primeFactors.card := card_erase_add_one hp
  rw [show t+n.primeFactors.card=t+1+R.card by omega,pow_add,
    Nat.totient_eq_div_primeFactors_mul]
  have whole := Nat.mul_dvd_mul tag rest
  unfold R at whole
  rw [mul_prod_erase _ (fun s => s-1) hp] at whole
  exact whole.trans (dvd_mul_left _ _)

theorem oddRows (big : 1<n) (eq : n-1=2^k*F) (odd : Odd F)
    (rows : ∀ q ∈ (n-1).primeFactors.erase 2,
      ∃ a : ZMod n, a^(n-1)=1 ∧ a^((n-1)/q) ≠ 1) : F ∣ n.totient := by
  apply OddWheel.supported big eq
  intro q hq
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hq
  have ne : q ≠ 2 := by
    intro e
    rw [e] at d
    have := Nat.odd_iff.mp odd
    omega
  have full : q ∣ n-1 := by rw [eq]; exact d.trans (dvd_mul_left _ _)
  exact rows q (mem_erase.mpr ⟨ne,pr.mem_primeFactors full (by omega)⟩)

theorem scaled (big : 1<n) (cp : n.Coprime 210) (d : 2^k ∣ n-1)
    (rows : ∀ q ∈ (n-1).primeFactors.erase 2,
      ∃ a : ZMod n, a^(n-1)=1 ∧ a^((n-1)/q) ≠ 1)
    {a : ZMod n} (top : a^(n-1)=1) (miss : a^((n-1)/2^k) ≠ 1) :
    (n-1)/2^k*2^n.primeFactors.card ∣ n.totient := by
  have pos := Nat.div_pos (Nat.le_of_dvd (by omega) d) (Nat.two_pow_pos k)
  obtain ⟨t,F,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  obtain ⟨p,hp,tag⟩ := tagged big d eq top miss
  have high := counted cp hp tag
  have full : n-1=2^(k+t)*F := by
    rw [pow_add,mul_assoc,← eq,Nat.mul_div_cancel' d]
  have low := oddRows big full odd rows
  have cop := (Nat.coprime_two_left.mpr odd).pow_left (t+n.primeFactors.card)
  rw [eq,show 2^t*F*2^n.primeFactors.card=2^(t+n.primeFactors.card)*F by
    rw [pow_add]; ring]
  exact cop.mul_dvd_of_dvd_of_dvd high low

theorem force (big : 1<n) (cp : n.Coprime 210) (bound : 2^k ≤ 16)
    (eq : n-1=2^k*F) (paid : F*2^n.primeFactors.card ∣ n.totient) : n.Prime := by
  let r := n.primeFactors.card
  obtain ⟨u,hu⟩ := paid
  let j := 2^r*u
  have ej : n.totient=F*j := hu.trans (mul_assoc _ _ _)
  have pos := Nat.totient_pos.mpr (show 0<n by omega)
  have pj : 0<j := Nat.pos_of_mul_pos_left (a := F) (by rw [← ej];exact pos)
  by_contra bad
  have lt : n.totient < n-1 := lt_of_le_of_ne (Nat.le_sub_one_of_lt (Nat.totient_lt n big))
    (fun h => bad ((Nat.totient_eq_iff_prime (by omega)).mp h))
  have small : j<2^k := Nat.lt_of_mul_lt_mul_left (a := F) (by
    rw [← ej,mul_comm F,← eq]
    exact lt)
  have v : 2^r ∣ j := dvd_mul_right _ _
  obtain ⟨_,few,h⟩ := OddWheel.gap bound small pj v
  have lower : 11*n ≤ 11*n.totient+r*n := OddWheel.defect cp
  have height : n=2^k*F+1 := by omega
  have form : 11*(2^k*F+1) ≤ 11*(F*j)+r*(2^k*F+1) := by
    rw [← height,← ej]
    exact lower
  have fee := Nat.mul_le_mul_right F h
  nlinarith only [fee,few,form]

theorem criterion (big : 1<n) (cp : n.Coprime 210) (bound : 2^k ≤ 16) (d : 2^k ∣ n-1)
    (rows : ∀ q ∈ (n-1).primeFactors.erase 2,
      ∃ a : ZMod n, a^(n-1)=1 ∧ a^((n-1)/q) ≠ 1)
    {a : ZMod n} (top : a^(n-1)=1) (miss : a^((n-1)/2^k) ≠ 1) : n.Prime :=
  force big cp bound (Nat.mul_div_cancel' d).symm (scaled big cp d rows top miss)

def gate (n : ℕ) (v : ZMod n × ZMod n) := decide
  (1<n ∧ n%2=1 ∧ n.Coprime 210 ∧
    (v.1^((n-1)/2)=1 ∨ v.1^((n-1)/2)= -1) ∧
    (v.2^((n-1)/2)=1 ∨ v.2^((n-1)/2)= -1) ∧
    ((n-1)%32 ≠ 0 ∨ v.1^((n-1)/16) ≠ 1 ∨ v.2^((n-1)/16) ≠ 1) ∧
    ((n-1).primeFactors.erase 2).filter (fun q => v.1^((n-1)/q) ≠ 1 ∨ v.2^((n-1)/q) ≠ 1) =
      (n-1).primeFactors.erase 2)

theorem sound {v : ZMod n × ZMod n} (ok : gate n v=true) : n.Prime := by
  rw [gate,decide_eq_true_eq,filter_eq_self] at ok
  obtain ⟨big,h,cp,x,y,c,t⟩ := ok
  have odd := Nat.odd_iff.mpr h
  have a := Relay.signs odd x
  have b := Relay.signs odd y
  have all : ∀ q ∈ (n-1).primeFactors.erase 2,
      ∃ u : ZMod n, u^(n-1)=1 ∧ u^((n-1)/q) ≠ 1 := by
    intro q hq
    rcases t q hq with ne | ne
    · exact ⟨v.1,a,ne⟩
    exact ⟨v.2,b,ne⟩
  by_cases low : (n-1)%32 ≠ 0
  · exact OddWheel.odds big odd ⟨cp,low⟩ all
  have dv : 2^4 ∣ n-1 := by change 16 ∣ n-1; omega
  rcases c.resolve_left low with left | right
  · exact criterion big cp (by decide : 2^4 ≤ 16) dv all a left
  exact criterion big cp (by decide : 2^4 ≤ 16) dv all b right

theorem principal :
    (18 : ZMod 17)^18=1 ∧ (18 : ZMod 289)^18 ≠ 1 ∧ (18 : ZMod 289)^288 ≠ 1 := by
  decide +kernel

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Sixteenth
