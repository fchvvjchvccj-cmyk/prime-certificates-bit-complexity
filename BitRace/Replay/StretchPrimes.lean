import BitRace.Replay.StretchResidual
import Mathlib.Data.Nat.Factorial.Basic

/-! The missing result is not a reject token either. Euclid's construction
19 m! - 1 supplies a prime outside the class four modulo nineteen,
as minus one is a quadratic nonresidue. No prime distribution is needed. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Blind

def square (n : ℕ) := ∃ z : Slot, (n:Slot) = z*z

theorem factor {n : ℕ} (hn : 0 < n) (bad : ¬ square n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p%19 ≠ 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ne : n ≠ 1 := by
      intro e
      exact bad ⟨1,by rw [e,Nat.cast_one,one_mul]⟩
    obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd ne
    by_cases cl : p%19=4
    · obtain ⟨t,eq⟩ := dvd
      have pos : 0 < t := by
        by_contra! no
        rw [Nat.eq_zero_of_le_zero no,mul_zero] at eq
        omega
      have small : t < n := by
        rw [eq]
        exact lt_mul_of_one_lt_left pos hp.one_lt
      have rem : ¬ square t := by
        rintro ⟨z,hz⟩
        have lift : (p:Slot) = 4 := (ZMod.natCast_eq_natCast_iff' p 4 19).mpr cl
        apply bad
        refine ⟨2*z,?_⟩
        rw [eq,Nat.cast_mul,lift,hz]
        ring
      obtain ⟨q,hq,dq,nq⟩ := ih t small pos rem
      exact ⟨q,hq,dq.trans (by rw [eq];exact Nat.dvd_mul_left _ _),nq⟩
    · exact ⟨p,hp,dvd,cl⟩

theorem outside (m : ℕ) : ∃ p : ℕ, m < p ∧ p.Prime ∧ p%19 ≠ 4 := by
  let t := 19*m.factorial-1
  have pos := Nat.factorial_pos m
  have ht : 0 < t := by unfold t;omega
  have rem : t%19=18 := by unfold t;omega
  have bad : ¬ square t := by
    rintro ⟨z,hz⟩
    have lift : (t:Slot) = 18 := (ZMod.natCast_eq_natCast_iff' t 18 19).mpr rem
    exact (by decide +kernel : ∀ v : Slot, v*v ≠ 18) z (hz.symm.trans lift)
  obtain ⟨p,hp,dv,diff⟩ := factor ht bad
  refine ⟨p,?_,hp,diff⟩
  by_contra! small
  have full := (Nat.dvd_factorial hp.pos small).trans (Nat.dvd_mul_left _ 19)
  have contra := Nat.dvd_sub full dv
  rw [show 19*m.factorial-t=1 by unfold t;omega] at contra
  exact hp.ne_one (Nat.dvd_one.mp contra)

theorem prime_misses {K n J : ℕ} (hk : 152 < 2^K)
    (fit : n < (2^K)^J) (hp : n.Prime) (out : n%19 ≠ 4) (x : ℕ) (i : Slot) :
    Mux.inspect K J n x i = .miss := by
  cases hit : Mux.inspect K J n x i with
  | miss => rfl
  | reject => exact (Mux.reject_safe hk hit hp).elim
  | restricted =>
    have ok : reported K J n x i = true := by
      rw [Mux.inspect] at hit
      split at hit
      · split at hit <;> contradiction
      · split at hit
        · assumption
        · contradiction
    exact (out ((reports_iff fit).mp ok).1.2).elim

theorem genuine {K m : ℕ} (hk : 152 < 2^K) (hm : 0 < m) (b : ℕ) :
    ∃ p J : ℕ, b ≤ p.size ∧ Odd p ∧ p.Coprime m ∧ p.Prime ∧
      J=(p.size+K+1)/K ∧ ∀ x i, Mux.inspect K J p x i = .miss := by
  have hK : 0 < K := by by_contra! no;rw [Nat.eq_zero_of_le_zero no,pow_zero] at hk;omega
  obtain ⟨p,large,prime,out⟩ := outside (m + 2^b + 2)
  have bits : b < p.size := Nat.lt_size.mpr (by omega)
  have mp : m < p := (Nat.le_add_right m (2^b)).trans_lt ((Nat.le_add_right _ 2).trans_lt large)
  have two : 2 < p := (Nat.le_add_left 2 _).trans_lt large
  have cop : p.Coprime m := prime.coprime_iff_not_dvd.mpr
    (fun d => mp.not_ge (Nat.le_of_dvd hm d))
  let J := (p.size+K+1)/K
  have fit := (stream_time J p hK prime.pos rfl).2
  exact ⟨p,J,bits.le,prime.odd_of_ne_two two.ne',cop,prime,rfl,
    prime_misses hk fit prime out⟩

theorem no_flag_only {K m : ℕ} (hk : 152 < 2^K) (hm : 0 < m) (b x : ℕ) (i : Slot) :
    ¬ ∃ decideFlag : Mux.Result → Bool, ∀ n J : ℕ, b ≤ n.size → Odd n → n.Coprime m →
      J=(n.size+K+1)/K → (decideFlag (Mux.inspect K J n x i) = true ↔ n.Prime) := by
  rintro ⟨f,correct⟩
  have hK : 0 < K := by by_contra! no;rw [Nat.eq_zero_of_le_zero no,pow_zero] at hk;omega
  obtain ⟨n,J,nb,miss⟩ := all_fixed hK hm b
  obtain ⟨p,L,pb,po,cp,hp,len,yes⟩ := genuine hk hm b
  have good := (correct p L pb po cp len).mpr hp
  rw [yes] at good
  apply miss.composite
  apply (correct n J nb miss.odd miss.clear miss.width).mp
  rw [miss.missed]
  exact good

end BitRace.PowerClass.Stretch.Nineteen.Blind
