import RaceTurnRace

/-! 独立的阶证书。检查者只看 y，不接受任何关于其生成过程的断言。 -/
namespace BitRace.PlusTrace.Turn.Order
open Solo

def ticket (q j D : ℕ) : Job := ⟨q,j,D,1⟩

def check (n q j D y : ℕ) : Bool :=
  if 1<n ∧ 1<q ∧ q<n ∧ j<n.size ∧ 0<D ∧ D≤n.size ∧ 0<y ∧ y<n then
    if q^(j+1) ∣ n-1 ∧ n<(q^(j+1))^3 then
      Strip.decideAll q && Solo.test n (ticket q j D) y
    else false
  else false

variable {n q j D y : ℕ}

theorem check_iff :
    check n q j D y=true ↔
    (1<n ∧ 1<q ∧ q<n ∧ j<n.size ∧ 0<D ∧ D≤n.size ∧ 0<y ∧ y<n) ∧
    (q^(j+1) ∣ n-1 ∧ n<(q^(j+1))^3) ∧ q.Prime ∧ Solo.test n (ticket q j D) y=true := by
  unfold check
  split_ifs <;> simp_all [Strip.correct]

theorem sound (h : check n q j D y=true) : n.Prime := by
  obtain ⟨⟨hn,hq,_,_,hD,_⟩,⟨hd,hw⟩,hp,hit⟩ := check_iff.mp h
  let : NeZero n := ⟨by omega⟩
  obtain ⟨_,_,hs,hx,he⟩ := (Solo.spec (by omega : 0<n)).mp hit
  simp only [ticket,Job.E,Job.Q,Job.H,one_mul] at hs hx he
  have hc : (q^D).Coprime n := by
    have hh := ((Nat.coprime_self_sub_left hn.le).mpr (Nat.coprime_one_left n)).of_dvd_left
      ((dvd_pow_self q (by omega : j+1≠0)).trans hd)
    exact hh.pow_left D
  obtain ⟨d,pr,div,ne⟩ := Solo.witness hc _ hx he
  let : Fact d.Prime := ⟨pr⟩
  let g := ZMod.castHom div (ZMod d)
  change g ((y:ZMod n)^(q^j)) ≠ 1 at ne
  rw [map_pow] at ne
  have hm : (g y)^(q^j*q^D)=1 := by rw [pow_mul,←map_pow,←map_pow,he,map_one]
  have nz : g y ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by have := hp.pos;positivity)] at hm
    exact zero_ne_one hm
  have hh : q^(j+1) ∣ orderOf (g y) := Solo.force hp (r:=1) (s:=D)
    (by rw [one_mul];exact orderOf_dvd_iff_pow_eq_one.mpr hm)
    (by rw [one_mul];exact fun h => ne (orderOf_dvd_iff_pow_eq_one.mp h))
  have hf := hh.trans (ZMod.orderOf_dvd_card_sub_one nz)
  have ht := Nat.one_lt_pow (by omega : j+1≠0) hq
  by_contra hno
  have sieve : Strip.sieve (q^(j+1)) n=false := by rwa [Cover.shortSieve ht hn hd]
  obtain ⟨m,heq⟩ := div
  have h₁ : 1 < m := by
    by_contra! hu
    rcases (by omega : m=0 ∨ m=1) with rfl|rfl
    · simp at heq;omega
    · simp at heq;exact hno (heq.symm ▸ pr)
  exact Strip.exclude (by omega) hw sieve ⟨d,m,pr.one_lt,h₁,heq,hf⟩

def verify (n q j D : ℕ) (z : Bits) : Bool :=
  if z.length=n.size then check n q j D (Duo.read z) else false

theorem accepted {z : Bits} (h : verify n q j D z=true) :
    n.Prime ∧ z.length=n.size ∧ 0<Duo.read z ∧ Duo.read z<n := by
  unfold verify at h
  split at h
  next he =>
    obtain ⟨⟨_,_,_,_,_,_,hl,hu⟩,_⟩ := check_iff.mp h
    exact ⟨sound h,he,hl,hu⟩
  · contradiction

end BitRace.PlusTrace.Turn.Order
