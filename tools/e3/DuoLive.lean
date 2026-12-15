import tools.e3.DuoGap

/-! 在指定大素因子上强制 a 等于二，在全模数上要求 a 不等于二。 -/
namespace BitRace.Replay.Composite.DuoStop

open BitRace.PlusTrace
variable {n a x p m i t c M b : ℕ}
open DeepHalf LiveReuse BitRace.Marked.MontGuard
variable {q L y r v : ℕ}

def complement (p v : ℕ) := (v+1)/p^((v+1).factorization p)
def bound (p v : ℕ) := 16*period p (complement p v)

structure Prepared (n p m v : ℕ) : Prop where
  trap : Trap n p m
  big : 3 < p
  odd : Odd (v+1)
  size : 8*bound p v ≤ n.size
  lift : ∀ c, 0<c → c ≤ bound p v → Nat.Coprime 3 c → n ≡ v+1 [MOD c]

theorem Prepared.choose (h : Prepared n p m v) (hi : i < 8) :
    ∃ z : Bits, z.length = WordScan.width n.size ∧ Marked.base z%64/8 = i ∧
      (Marked.base z).Coprime n ∧ Marked.base z ≡ 2*radix n [MOD p] ∧
      Narrow n (Marked.base z) := by
  let q := complement p v
  let L := period p q
  let w := WordScan.width n.size
  let T := 2^(w+3)
  have hp := h.trap.prime
  have oq : Odd q := h.odd.of_dvd_nat (Nat.ordCompl_dvd _ _)
  have cp : p.Coprime q := Nat.coprime_ordCompl hp (by omega : v+1 ≠ 0)
  have pos : 0<L := by unfold L period;have := oq.pos;have := hp.pos;positivity
  obtain ⟨k,lo,up⟩ := size_window pos h.size
  obtain ⟨r,hr⟩ := target_residue hp h.big oq cp k i (radix n)
  obtain ⟨c,lc,uc,left,right,res,ne⟩ :=
    coefficient (by positivity : 0 < 3^k) pos lo up r (Narrow n)
      (one_narrow h.trap.odd.pos pos (h.trap.three.pow_left k) h.size)
  obtain ⟨tag,modp,modq⟩ := hr c res
  have cr : (radix n).Coprime n := by
    unfold radix
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr h.trap.odd
  have c₁ : c.Coprime (3*q) := modq.gcd_eq.trans (Nat.coprime_one_left _)
  have c₂ : c.Coprime p := by
    have cu : (2*radix n).Coprime p :=
      Nat.Coprime.of_dvd_right h.trap.dv ((Nat.coprime_two_left.mpr h.trap.odd).mul_left cr)
    exact Nat.Coprime.of_dvd_left (dvd_mul_right _ _)
      (show (c*3^k).Coprime p from modp.gcd_eq.trans cu)
  have c₃ : c.Coprime (v+1) := by
    have e : p^((v+1).factorization p)*q=v+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
    exact e ▸ (c₂.pow_right ((v+1).factorization p)).mul_right
      (Nat.Coprime.of_dvd_right (dvd_mul_left q 3) c₁)
  have c₄ : n.Coprime c :=
    (h.lift c lc uc (Nat.Coprime.of_dvd_left (dvd_mul_right _ _) c₁.symm)).gcd_eq.trans c₃.symm
  have hd : c*3^k%64 = 8*i+3 := Eq.trans tag (Nat.mod_eq_of_lt (by omega))
  change T < c*3^k at left
  change c*3^k < 2*T at right
  have ht : T = 2^w*8 := by unfold T;rw [pow_add];rfl
  obtain ⟨z,hz,hy⟩ := encode (a:=c*3^k/8) (w:=w) (by omega) (by rw [pow_succ];omega)
  have hx : Marked.base z = c*3^k := by rw [Marked.base,hy];omega
  refine ⟨z,hz,?_⟩
  rw [hx]
  exact ⟨by omega,c₄.symm.mul_left (h.trap.three.pow_left _),modp,ne⟩

theorem Prepared.live (h : Prepared n p m v) (hm : 131072 ≤ M) (hb : M ≤ n.size) (hi : i < 8) :
    ∃ z, Late M n i z ∧ value n z ≡ 2 [MOD p] ∧ value n z ≠ 2 ∧ Narrow n (Marked.base z) := by
  obtain ⟨z,hz,tag,raw,hp,ne⟩ := h.choose hi
  have H := h.trap
  have cr : (radix n).Coprime n := by
    unfold radix
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr H.odd
  have ha : Marked.base z ≡ value n z*radix n [MOD n] := represented H.odd.pos cr
  have cop : (value n z).Coprime n :=
    Nat.Coprime.of_dvd_left (dvd_mul_right _ _)
      (show (value n z*radix n).Coprime n from ha.gcd_eq.symm.trans raw)
  have a2 : value n z ≡ 2 [MOD p] := Nat.ModEq.cancel_right_of_coprime
    (Nat.Coprime.of_dvd_left H.dv cr.symm).gcd_eq_one ((ha.of_dvd H.dv).symm.trans hp)
  have avoid : ¬ value n z^(12*m) ≡ 1 [MOD p] := by
    intro eq
    have lt := (Nat.pow_le_pow_left (by decide : 2 ≤ 1024) (12*m)).trans_lt H.huge
    have := H.pos
    exact (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : 12*m ≠ 0)).ne'
      (((a2.symm.pow _).trans eq).eq_of_lt_of_lt lt H.prime.one_lt)
  obtain ⟨no,last,miss⟩ := H.reduce cop avoid
  have reach : Dispatch.reached 16384 M n z := by
    refine ⟨hb,H.odd,hz,decide_eq_false ?_⟩
    intro hit
    exact no (Nat.ModEq.cancel_right_of_coprime raw.symm.gcd_eq_one (by rw [one_mul];exact hit))
  rw [Nat.ModEq,Nat.mod_eq_of_lt H.prime.one_lt] at last
  refine ⟨z,⟨by_factor hm reach H.dv H.prime.one_lt last,raw,cop,tag,miss⟩,a2,?_,ne⟩
  intro eq
  apply distinct H.big ne
  rw [eq,Nat.ModEq,Nat.mod_eq_of_lt (Frame.raw_base (by omega : 2048 ≤ n.size) hz).2] at ha
  exact ha

end BitRace.Replay.Composite.DuoStop
