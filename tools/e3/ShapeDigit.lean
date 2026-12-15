import tools.e3.ShapePrime

/-! 两项时完整检查间距是否为二幂。其他项数使用最低字节的素性与幂剩余类条件。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

def dyad (g : ℕ) := ∃ a : ℕ, g+1 = 2^a

theorem split (h : Rad ≤ g) : dyad g ↔ g%Rad = 255 ∧ dyad (g/Rad) := by
  unfold dyad Rad at *
  constructor
  · rintro ⟨a,e⟩
    have lo : 8 ≤ a := by
      by_contra! lt
      have := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) lt
      norm_num at this
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [pow_add] at e
    norm_num at e
    exact ⟨by omega,j,by omega⟩
  · rintro ⟨lo,j,e⟩
    refine ⟨8+j,?_⟩
    rw [pow_add]
    norm_num
    omega

def smallPower (a : Digit) : Bool := decide (∃ j : Fin 9, a.val+1=2^j.val)

theorem final_power (h : g < Rad) : smallPower (tag g).1 = true ↔ dyad g := by
  simp only [smallPower,tag,Nat.mod_eq_of_lt h,decide_eq_true_eq]
  constructor
  · rintro ⟨a,e⟩;exact ⟨a.val,e⟩
  · rintro ⟨a,e⟩
    have le : a < 9 := by
      by_contra! ge
      have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ge
      unfold Rad at h
      norm_num at this
      omega
    exact ⟨⟨a,le⟩,e⟩

def orbit (d : Counter) (a : Digit) : Bool :=
  (if d.2 then decide (d.1.val%2=0) else decide ((d.1.val+1).Prime)) &&
    decide (∃ i : Fin 128, (d.1.val+1)^i.val % Rad = (a.val+1)%Rad)

theorem orbit_ok (pr : (t+1).Prime) (nt : t ≠ 1) (e : g+1=(t+1)^j) :
    orbit (tag t) (tag g).1 = true := by
  have odd := pr.odd_of_ne_two (by omega)
  have cp : (t+1).Coprime Rad :=
    (Nat.coprime_two_right.mpr odd).pow_right 8
  have pow := Nat.ModEq.pow_totient cp
  rw [show Rad = 2^8 from rfl,Nat.totient_prime_pow Nat.prime_two (by decide)] at pow
  change (t+1)^128 ≡ 1 [MOD Rad] at pow
  have red : (t+1)^(j%128) ≡ g+1 [MOD Rad] := by
    rw [e]
    have eq := (pow.pow (j/128)).mul_left ((t+1)^(j%128))
    rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at eq
    exact eq.symm
  unfold orbit
  rw [Bool.and_eq_true]
  constructor
  · by_cases step : Rad ≤ t
    · rw [ite_eq_left (show (tag t).2 = true from decide_eq_true step)]
      change decide (t%Rad%2=0) = true
      apply decide_eq_true
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ Rad)]
      obtain ⟨k,hk⟩ := odd
      omega
    · rw [ite_eq_right (show (tag t).2 ≠ true from fun e => step (of_decide_eq_true e))]
      have a : (tag t).1.val = t := Nat.mod_eq_of_lt (lt_of_not_ge step)
      simp only [a]
      exact decide_eq_true pr
  · apply decide_eq_true
    refine ⟨⟨j%128,Nat.mod_lt _ (by decide)⟩,?_⟩
    have a : t%Rad+1 ≡ t+1 [MOD Rad] := (Nat.mod_modEq ..).add_right _
    have b : g%Rad+1 ≡ g+1 [MOD Rad] := (Nat.mod_modEq ..).add_right _
    exact ((a.pow _).trans red).trans b.symm

inductive Mode
  | first | binary | fixed (ok : Bool)
  deriving Fintype

def allow : Mode → ℕ → ℕ → Prop
  | .first,g,t => if t=1 then dyad g else orbit (tag t) (tag g).1 = true
  | .binary,g,_ => dyad g
  | .fixed ok,_,_ => ok = true

theorem possible (len : 0 < t) (hp : (rep (g+1) (t+1)).Prime) : allow .first g t := by
  obtain ⟨pr,a,e⟩ := necessary (by omega) (by omega) hp
  by_cases one : t=1
  · subst t
    exact show dyad g from ⟨a,e⟩
  · simp only [allow,one,ite_false]
    exact orbit_ok pr one e

end BitRace.Replay.Composite.ShapeTest
