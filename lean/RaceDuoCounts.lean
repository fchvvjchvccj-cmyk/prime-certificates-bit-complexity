import RaceDuoGate

/-! 从域中的成功个数推到固定长度二进制字。范围外的字直接失败。
    后继总迹会失败的字可在模幂之前用雅可比符号剔除。 -/
namespace BitRace.PlusTrace.Duo
open Finset
variable {p b : ℕ}

theorem small (h : 16 ≤ b) : 6*(b+1) ≤ 2^b := by
  induction b,h using Nat.le_induction with
  | base => decide
  | succ b hb ih => rw [pow_succ];omega

theorem bulk (hb : 96 ≤ p.size) :
    512*p.size*(side (height p.size)^2)^2 ≤ p := by
  have hx : p.size ≤ 2^(p.size/6) := by
    have := small (by omega : 16 ≤ p.size/6)
    omega
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx)).trans
  rw [show 512=(2:ℕ)^9 by decide,side,← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact Nat.lt_size.mp (by unfold height;omega)

def attempt (n a : ℕ) := openWord n a && check n a

theorem attempt_eq (n a : ℕ) : attempt n a=check n a := by
  apply Bool.eq_iff_iff.mpr
  rw [attempt,Bool.and_eq_true]
  refine ⟨And.right,fun ha => ⟨?_,ha⟩⟩
  have pr := sound ha
  let : Fact n.Prime := ⟨pr⟩
  obtain ⟨hp,_,hl,he,ht,_⟩ := (check_iff pr.pos).mp ha
  have hv : (a:ZMod n)≠0 := by
    intro h
    rw [h,zero_pow (by omega : n-1≠0)] at he
    exact zero_ne_one he
  have hh := (gate hp (a:ZMod n)).mpr ⟨hv,ht⟩
  rwa [ZMod.val_natCast,Nat.mod_eq_of_lt hl] at hh

def width (n : ℕ) := max 1 n.size

def choose (n a : ℕ) :=
  if n.size<36 then EuclidStrip.decideAll n else attempt n a

theorem safe {n a : ℕ} (h : choose n a=true) : n.Prime := by
  unfold choose at h
  split at h
  · exact (EuclidStrip.correct n).mp h
  · rw [attempt_eq] at h;exact sound h

variable [Fact p.Prime]

theorem fullRate (hb : 36 ≤ p.size) : 3*2^p.size ≤ 16*(win p).card := by
  have ht : 2^(p.size-1) ≤ p := Nat.lt_size.mp (by omega)
  have := success hb
  rw [← Nat.sub_add_cancel (by omega : 1≤p.size),pow_succ]
  omega

theorem lateRate (hb : 96 ≤ p.size) :
    8*p.size*(late p).card ≤ (win p).card := by
  have hp : 2^95 ≤ p := Nat.lt_size.mp (by omega)
  have ht := Nat.mul_le_mul_left (8*p.size) (late_bound (by omega : 2<p))
  have hu := bulk hb
  have hv := success (by omega : 36 ≤ p.size)
  nlinarith only [ht,hu,hv]

omit [Fact p.Prime] in
theorem complete (pr : p.Prime) :
    ∃ a < 2^width p, choose p a=true := by
  let : Fact p.Prime := ⟨pr⟩
  by_cases h : p.size<36
  · exact ⟨0,by positivity,by simp [choose,h,EuclidStrip.correct,pr]⟩
  have hb : 36 ≤ p.size := by omega
  have := success hb
  have := pr.two_le
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<(win p).card)
  have hw : width p=p.size := by unfold width;omega
  refine ⟨x.val,(ZMod.val_lt x).trans (by rw [hw];exact Nat.lt_size_self _),?_⟩
  rw [choose,ite_eq_right h,attempt_eq]
  exact (mem_filter.mp hx).2

end BitRace.PlusTrace.Duo
