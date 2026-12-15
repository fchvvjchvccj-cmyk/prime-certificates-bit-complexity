import BitRace.Replay.CoverVisible
import RaceCoverReplay

/-! 对任意合格的部分因子表，覆盖判据只需要末积非零。
    仍须付取得并认证实际表、算幂、累积乘积与排除两行的费用。 -/

namespace BitRace.PlusTrace.Cover.Free
open Duo.Free

variable {R S P : Type} [CommRing R] [DecidableEq R] [CommRing S] [Field P]
  {k q n m r a : ℕ} {x : R} {l : List ℕ}


def check (n r : ℕ) (l : List ℕ) (a : ℕ) : Bool :=
  let x := EuclidStrip.binary (a:ZMod n) r
  let w := walk x 1 l
  decide (1<n ∧ 0<a ∧ a<n ∧ EuclidStrip.binary x l.prod=1 ∧ n<w.1^3 ∧
    w.2 ≠ 0 ∧ rows w.1 n=false)

theorem sound (h : Part n r l) (ha : check n r l a=true) : n.Prime := by
  simp only [check,decide_eq_true_eq,EuclidStrip.binary_eq] at ha
  obtain ⟨hn,_,_,ht,hw,hu,hrow⟩ := ha
  let x := (a:ZMod n)^r
  let F := (walk x 1 l).1
  have hf : 1<F := by
    change n<F^3 at hw
    by_contra! hh
    have := Nat.pow_le_pow_left hh 3
    omega
  have hd : F ∣ n-1 := by
    rw [h.split]
    have he := divisor x 1 l
    rw [one_mul] at he
    exact he.trans (dvd_mul_left _ _)
  have clear : EuclidStrip.sieve F n=false := by
    rw [shortSieve hf hn hd]
    exact hrow
  apply (EuclidStrip.criterion (L := F) (by omega) hw _).mp clear
  intro composite
  obtain ⟨p,hp,dv,place⟩ := visible hn h ht hu
  obtain ⟨q,eq⟩ := dv
  have qbig : 1<q := by
    by_contra! small
    have np : n=p := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with h|h <;> rw [h] at eq <;> simp_all
    exact composite (np.symm ▸ hp)
  exact ⟨p,q,hp.one_lt,qbig,eq,place⟩

theorem check_eq (h : Part n r l) (a : ℕ) : check n r l a = Cover.check n r l a := by
  apply Bool.eq_iff_iff.mpr
  by_cases hn : 0<n
  · have sp := Cover.spec (r := r) (l := l) (a := a) hn
    dsimp only at sp
    rw [sp]
    have safe := sound (a := a) h
    simp only [check,decide_eq_true_eq,EuclidStrip.binary_eq] at safe ⊢
    constructor
    · rintro hit
      let : Fact n.Prime := ⟨safe hit⟩
      obtain ⟨a,b,c,d,e,f,g⟩ := hit
      exact ⟨a,b,c,d,e,isUnit_iff_ne_zero.mpr f,g⟩
    · rintro ⟨a,b,c,d,e,f,g⟩
      have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr a.ne'
      exact ⟨a,b,c,d,e,f.ne_zero,g⟩
  · simp [check,Cover.check,show n=0 by omega]

def choose (n a : ℕ) : Bool :=
  if n.size<36 then EuclidStrip.decideAll n
  else if a=0 ∨ n≤a then false
  else check n (parts n).1 (parts n).2 a

theorem choose_eq (n a : ℕ) : choose n a = Cover.choose n a := by
  unfold choose Cover.choose
  by_cases low : n.size<36
  · simp [low]
  simp only [ite_eq_right low,check_eq (parts_spec (by omega : 36≤n.size)).1]

end BitRace.PlusTrace.Cover.Free
