import RaceCoverPick

/-! 结论对每个达到停止条件的部分分解成立，允许替换寻找因子的算法。 -/
namespace BitRace.PlusTrace.Cover
open Finset
variable {n a p r : ℕ} {l : List ℕ}

def choose (n a : ℕ) : Bool :=
  if n.size<36 then EuclidStrip.decideAll n
  else if a=0 ∨ n≤a then false
  else
    let s := parts n
    check n s.1 s.2 a

theorem choose_eq (hb : 36 ≤ n.size) (a : ℕ) :
    choose n a = check n (parts n).1 (parts n).2 a := by
  have hn : 2^35 ≤ n := Nat.lt_size.mp (by omega)
  rw [choose,ite_eq_right (by omega : ¬n.size<36)]
  split
  next h =>
    symm
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨_,ha,hl,_⟩ := (spec (by omega : 0<n)).mp he
    omega
  · rfl

theorem safe (h : choose n a=true) : n.Prime := by
  by_cases hb : n.size<36
  · rw [choose,ite_eq_left hb] at h
    exact (EuclidStrip.correct _).mp h
  have hh := Nat.le_of_not_gt hb
  rw [choose_eq hh] at h
  exact sound (parts_spec hh).1 h

variable [Fact p.Prime]

theorem rate (hb : 36 ≤ p.size) (h : Part p r l) (he : Enough p r l) :
    (8*p.size-1)*p ≤ 8*p.size*(winners p r l).card := by
  have hh : 16*p.size ≤ p := by
    have := fits hb
    have hx : 0<radius p^2 := by unfold radius;positivity
    have := Nat.le_mul_of_pos_right (16*p.size) hx
    have := (Fact.out : p.Prime).one_lt
    omega
  have hu := Nat.mul_le_mul_left (16*p.size) (count h)
  unfold Enough at he
  rw [Nat.sub_mul,one_mul]
  rw [mul_add,mul_add,mul_one] at hu
  have ht := (Fact.out : p.Prime).one_lt
  have he' : 16*p.size*volume p r l ≤ p := by omega
  apply Nat.sub_le_iff_le_add.mpr
  nlinarith only [hh,he',hu]

abbrev wins (p : ℕ) [Fact p.Prime] := winners p (parts p).1 (parts p).2

theorem full (hb : 36 ≤ p.size) :
    (8*p.size-1)*2^p.size ≤ 16*p.size*(wins p).card := by
  have hh : 2^(p.size-1) ≤ p := Nat.lt_size.mp (by omega)
  have ht := rate hb (parts_spec hb).1 (parts_spec hb).2
  have hm := Nat.mul_le_mul_left (8*p.size-1) hh
  have he : 2^p.size = 2^(p.size-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [he]
  unfold wins
  nlinarith only [hm,ht]

omit [Fact p.Prime] in
theorem complete (hp : p.Prime) : ∃ a<2^Duo.width p, choose p a=true := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h : p.size<36
  · exact ⟨0,by positivity,by simp [choose,h,EuclidStrip.correct,hp]⟩
  have hb : 36 ≤ p.size := by omega
  have ht := full hb
  have hv : 0<(8*p.size-1)*2^p.size := Nat.mul_pos (by omega) (by positivity)
  have hc := Nat.pos_of_mul_pos_left (hv.trans_le ht)
  obtain ⟨x,hx⟩ := card_pos.mp hc
  have hw : Duo.width p=p.size := by unfold Duo.width;omega
  refine ⟨x.val,(ZMod.val_lt x).trans (by rw [hw];exact Nat.lt_size_self _),?_⟩
  rw [choose_eq hb]
  exact (mem_filter.mp hx).2

end BitRace.PlusTrace.Cover
