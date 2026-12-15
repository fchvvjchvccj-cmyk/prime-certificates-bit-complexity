import MultiRows
import HighJetExit

/-! 全一输入在共同周期一时，可以把所有局部素模数吸收到同一个主项中。 -/
namespace BitRace.OrbitEnd.Multi
open Credit Replay.Composite ShapeTest.Power

variable {n b p q F : ℕ} {L : List Packet} {a : Packet}

def extend (F : ℕ) (L : List Packet) := F*(L.map Packet.h).prod

theorem addOne (eq : n+1=2^b) (two : 2≤n) (ok : Packet.Valid n 1 a) :
    a.h ∣ n-1 ∧ ∀ p : ℕ, p.Prime → p ∣ n → a.h ∣ p-1 := by
  have pos : 0<b := by
    by_contra! h
    rw [show b=0 by omega,pow_zero] at eq
    omega
  have ev : 2 ∣ n+1 := eq.symm ▸ dvd_pow_self _ pos.ne'
  have t : (n-1)*(n+1)=n^2-1 := by
    symm
    apply Nat.sub_eq_of_eq_add
    nlinarith [congrArg (fun z => z*(n+1)) (Nat.sub_add_cancel (by omega : 1≤n))]
  have h : n^2 ≡ 1 [MOD a.h] := ok.2.1.2
  have d := (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 n (by omega))).mp h.symm
  rw [←t] at d
  have hn : a.h ∣ n-1 := by
    rcases ok.1.dvd_mul.mp d with l|l
    · exact l
    rw [eq] at l
    have e := (Nat.prime_dvd_prime_iff_eq ok.1 Nat.prime_two).mp (ok.1.dvd_of_dvd_pow l)
    rw [e];omega
  refine ⟨hn,?_⟩
  intro p hp dv
  obtain ⟨i,_,e⟩ := ok.2.1.1.2.2 p hp dv
  have one := ((Nat.modEq_iff_dvd' (by omega : 1≤n)).mpr hn).symm
  simpa using fromPower hp e (k:=1) (by simpa using one)

theorem upper (ok : Good n 1 L) : 2^total L ≤ (L.map Packet.h).prod^2 := by
  induction L with
  | nil => simp [total]
  | cons v V step =>
    have h := ok.2 v List.mem_cons_self
    have l := Packet.lower (a:=v) h.1.pos
    have u : v.unit≤v.h^2 := by
      unfold Packet.unit
      split
      · exact le_rfl
      exact Nat.le_self_pow (by decide) _
    change 2^(v.points+total V) ≤ (v.h*(V.map Packet.h).prod)^2
    rw [pow_add,mul_pow]
    exact Nat.mul_le_mul (l.trans u) (step ⟨(List.pairwise_cons.mp ok.1).2,
      fun w hw => ok.2 w (List.mem_cons_of_mem _ hw)⟩)

theorem collect (eq : n+1=2^b) (two : 2≤n) (base : Anchor n F)
    (ok : Good n 1 L) (cp : ∀ a ∈ L, F.Coprime a.h) :
    Anchor n (extend F L) ∧ 2^total (seed F::L) ≤ (extend F L)^2 := by
  constructor
  case right =>
    have low : 2^(seed F).points ≤ F^2 :=
      Packet.lower (a:=seed F) (show 0<F by have := base.1;omega)
    change 2^((seed F).points+total L) ≤ _
    rw [pow_add,extend,mul_pow]
    exact Nat.mul_le_mul low (upper ok)
  induction L generalizing F with
  | nil => simpa [extend] using base
  | cons a L ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp ok.1
    have ha := ok.2 _ List.mem_cons_self
    have ht : Good n 1 L := ⟨tail,fun x hx => ok.2 x (List.mem_cons_of_mem _ hx)⟩
    have cop := cp a List.mem_cons_self
    obtain ⟨big,f,p,hp,dv,fp⟩ := base
    obtain ⟨m,r⟩ := addOne eq two ha
    have next : Anchor n (F*a.h) :=
      ⟨big.trans_le (Nat.le_mul_of_pos_right F ha.1.pos),cop.mul_dvd_of_dvd_of_dvd f m,
        p,hp,dv,cop.mul_dvd_of_dvd_of_dvd fp (r p hp dv)⟩
    have b' := ih next ht (fun x hx =>
      (cp x (List.mem_cons_of_mem _ hx)).mul_left
        ((Nat.coprime_primes ha.1 (ht.2 x hx).1).mpr (before x hx).ne))
    simpa [extend,mul_assoc] using b'

end BitRace.OrbitEnd.Multi
