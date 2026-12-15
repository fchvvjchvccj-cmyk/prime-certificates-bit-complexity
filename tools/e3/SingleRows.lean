import tools.e3.SingleProbe

/-! n=2FH+1，筛模数为 4F。H 的大小和小模同余决定两侧判别式的排除。 -/
namespace BitRace.Replay.Composite.SingleLate

open BitRace.PlusTrace.EuclidStrip
open BitRace.PlusTrace.Band (proper)

structure Shape (F H n : ℕ) : Prop where
  lo : 4 < H
  hi : H+4 < F
  eq : n = 2*F*H+1
  four : H%4 = 1
  f5 : (F : ZMod 5) = 1
  h5 : (H : ZMod 5) = 1
  f7 : (F : ZMod 7) = 1
  h7 : (H : ZMod 7) = 5

variable {F H n L z r q : ℕ} {p : Bool}

private theorem smallBase (k : ℤ) (lt : z < L^2)
    (e : (r:ℤ) + signed p q*n = z + k*(L:ℤ)^2) :
    base L n r q p = z := by
  unfold base
  rw [e,Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by exact_mod_cast lt),
    Int.toNat_natCast]

theorem Shape.range (h : Shape F H n) : 4*F+4 < n ∧ 2*n+4*F+4 < (4*F)^2 := by
  have := h.lo
  have := h.hi
  rw [h.eq];constructor <;> nlinarith

theorem Shape.mod5 (h : Shape F H n) : (n : ZMod 5) = 3 := by
  rw [h.eq];push_cast;rw [h.f5,h.h5];decide

theorem Shape.left (h : Shape F H n) : row (4*F) n (2*F+1) 1 true = false := by
  have ⟨lo,hi⟩ := h.range
  have miss : proper n (2*F+1) = false := by
    apply decide_eq_false
    rintro ⟨_,_,hd⟩
    have hn : (2*F+1)*H = n+(H-1) := by have := h.lo; rw [h.eq,add_mul,one_mul];omega
    have dv := (Nat.dvd_add_right hd).mp (hn ▸ dvd_mul_right (2*F+1) H :
      2*F+1 ∣ n+(H-1))
    have := h.lo
    have := h.hi
    have := Nat.le_of_dvd (by omega : 0 < H-1) dv
    omega
  have base1 : base (4*F) n (2*F+1) 1 true = (2*F+1)+1*n := by
    apply smallBase 0 (by omega);simp [signed]
  rw [row,base1]
  refine Bool.or_eq_false_iff.mpr ⟨plus (by omega) (by decide) (by omega) (by simpa),
    noPlus (by omega) ?_⟩
  intro t e
  have a := congrArg (Nat.cast : ℕ → ZMod 5) e
  push_cast at a
  rw [h.mod5,h.f5] at a
  exact nsFive t ((eq_sub_of_add_eq a).trans (by decide))

theorem Shape.right (h : Shape F H n) : row (4*F) n (2*F-1) 1 false = false := by
  have ⟨lo,hi⟩ := h.range
  have := h.hi
  have sub : 1 ≤ 2*F := by omega
  have miss : proper n (2*F-1) = false := by
    apply decide_eq_false
    rintro ⟨_,_,hd⟩
    have hn : n = (2*F-1)*H + (H+1) := by rw [h.eq];zify [sub];ring
    rw [hn,Nat.dvd_add_right (dvd_mul_right _ _)] at hd
    have := Nat.le_of_dvd (by omega : 0 < H+1) hd
    omega
  let z := (4*F)^2 + (2*F-1) - n
  have base1 : base (4*F) n (2*F-1) 1 false = z := by
    apply smallBase (-1) (by unfold z;omega)
    unfold z signed
    simp only [Bool.false_eq_true,ite_false]
    push_cast [show n ≤ (4*F)^2+(2*F-1) by omega,sub]
    ring
  rw [row,base1]
  refine Bool.or_eq_false_iff.mpr ⟨minus (by omega) (by omega) (by unfold gap z;omega) miss,
    noMinus (a := z) (by omega) (by unfold gap;omega) ?_⟩
  intro t e
  have a := congrArg (Nat.cast : ℕ → ZMod 5) e
  unfold z at a
  push_cast [show n ≤ (4*F)^2+(2*F-1) by omega,sub] at a
  rw [h.mod5,h.f5] at a
  exact nsFive t (a.trans (by decide))

theorem Shape.middle (h : Shape F H n) : row (4*F) n 2 2 true = false := by
  have ⟨lo,hi⟩ := h.range
  have base1 : base (4*F) n 2 2 true = 2+2*n := by
    apply smallBase 0 (by omega);simp [signed]
  rw [row,base1]
  refine Bool.or_eq_false_iff.mpr ⟨plus (by decide) (by decide) (by omega) (by simp [proper]),
    noPlus (by decide) ?_⟩
  intro t e
  have a := congrArg (Nat.cast : ℕ → ZMod 5) e
  push_cast at a
  rw [h.mod5,h.f5] at a
  exact nsFive t ((eq_sub_of_add_eq a).trans (by decide))

theorem Shape.near (h : Shape F H n) : row (4*F) n 1 (2*F-1) false = false := by
  have ⟨lo,hi⟩ := h.range
  have hf := h.hi
  have hl : n+1 < 4*F^2+2*F := by rw [h.eq];nlinarith
  let z := 12*F^2+n+1-2*F
  have bd : z < (4*F)^2 := by unfold z; nlinarith [Nat.sub_add_cancel (by omega : 2*F ≤ 12*F^2+n+1)]
  have base1 : base (4*F) n 1 (2*F-1) false = z := by
    apply smallBase (-((H/4:ℕ):ℤ)-1) bd
    have hc : (H:ℤ) = 4*(↑(H/4:ℕ):ℤ)+1 := by exact_mod_cast (show H=4*(H/4)+1 by have := h.four;omega)
    unfold z signed
    simp only [Bool.false_eq_true,ite_false]
    push_cast [show 2*F ≤ 12*F^2+n+1 by omega,show 1 ≤ 2*F by omega]
    rw [h.eq];push_cast at hc ⊢;linear_combination -4*(F:ℤ)^2*hc
  rw [row,base1]
  refine Bool.or_eq_false_iff.mpr ⟨noMinus (a := (4*F)^2-z) (by decide) (by unfold gap;omega) ?_,
    noMinus (a := z) (by decide) (by unfold gap;omega) ?_⟩
  · intro t e
    have hn : (n:ZMod 7) = 4 := by rw [h.eq];push_cast;rw [h.f7,h.h7];decide
    have a := congrArg (Nat.cast : ℕ → ZMod 7) e
    rw [Nat.cast_pow,Nat.cast_add,Nat.cast_pow,Nat.cast_sub bd.le] at a
    unfold z at a
    push_cast [show 2*F ≤ 12*F^2+n+1 by omega,show 1 ≤ 2*F by omega] at a
    rw [hn,h.f7] at a
    exact nsSeven t (a.trans (by decide))
  · intro t e
    have a := congrArg (Nat.cast : ℕ → ZMod 5) e
    unfold z at a
    push_cast [show 2*F ≤ 12*F^2+n+1 by omega,show 1 ≤ 2*F by omega] at a
    rw [h.mod5,h.f5] at a
    exact nsFive t (a.trans (by decide))

theorem Shape.last (h : Shape F H n) : row (4*F) n 0 (4*F) true = false := by
  have hi := h.hi
  have lo := h.lo
  have base1 : base (4*F) n 0 (4*F) true = 4*F*(2*F+1) := by
    apply smallBase ((↑(H/2:ℕ):ℤ)) (by nlinarith)
    have hc : (H:ℤ) = 2*(↑(H/2:ℕ):ℤ)+1 := by exact_mod_cast (show H=2*(H/2)+1 by have := h.four;omega)
    simp only [signed,ite_true,h.eq]
    push_cast at hc ⊢;linear_combination 8*(F:ℤ)^2*hc
  have miss (i : ℕ) (hp : 1 ≤ i) (h3 : i ≤ 3) : proper n (2*F*i+1) = false := by
    apply decide_eq_false
    rintro ⟨_,_,hd⟩
    have hn : (2*F*i+1)*H = i*n + (H-i) := by
      rw [h.eq];zify [show i ≤ H by omega];ring
    have dv := hd.trans (dvd_mul_left _ i)
    have dl := (Nat.dvd_add_right dv).mp (hn ▸ dvd_mul_right (2*F*i+1) H :
      2*F*i+1 ∣ i*n+(H-i))
    have := Nat.le_of_dvd (by omega : 0 < H-i) dl
    have := Nat.le_mul_of_pos_right (2*F) hp
    omega
  rw [row,base1]
  simp only [probe,ite_true,show 4*F*(2*F+1)+(4*F)^2 = 4*F*(2*F*3+1) by ring,
    Nat.mul_div_cancel_left _ (by omega : 0 < 4*F)]
  exact Bool.or_eq_false_iff.mpr ⟨by simpa using miss 1 le_rfl (by decide),miss 3 (by decide) le_rfl⟩

theorem Shape.clear (h : Shape F H n) : sieve (4*F) n = false := by
  have hi := h.hi
  have lo := h.lo
  have nr : n%(4*F) = 2*F+1 := by
    have e : n = 2*F+1+4*F*(H/2) := by
      rw [h.eq]
      have := h.four
      have q : H=2*(H/2)+1 := by omega
      nlinarith only [congrArg (fun x => 2*F*x) q]
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have aux (i : ℕ) : BitRace.PlusTrace.EuclidStrip.run (4*F) n i 1 0 (2*F-1) (4*F) true = false := by
    cases i <;> simp [BitRace.PlusTrace.EuclidStrip.run,h.last]
  have r1 : 4*F%(2*F+1) = 2*F-1 := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
  have q1 : 4*F/(2*F+1) = 1 := Nat.div_eq_of_lt_le (by omega) (by simp;omega)
  have r2 : (2*F+1)%(2*F-1) = 2 := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
  have q2 : (2*F+1)/(2*F-1) = 1 := Nat.div_eq_of_lt_le (by omega) (by simp;omega)
  have fuel : 4 ≤ 2*(4*F).size := by
    have := Nat.lt_size.mpr (show 2^1 ≤ 4*F by omega);omega
  obtain ⟨i,he⟩ := Nat.exists_eq_add_of_le fuel
  rw [sieve,nr,he,add_comm 4 i]
  have q3 : 1+(2*F-1)/2*2 = 2*F-1 := by omega
  have q4 : 2+2*(2*F-1) = 4*F := by omega
  simp only [BitRace.PlusTrace.EuclidStrip.run,h.left,h.right,h.middle,h.near,
    r1,q1,r2,q2,mul_one,zero_add,show 1+1=2 by rfl,show (2*F-1)%2=1 by omega,
    q3,show 2%1=0 by decide,show 2/1=2 by decide,q4,aux,Bool.not_true,Bool.not_false,
    Bool.false_or,Bool.and_false]

end BitRace.Replay.Composite.SingleLate
