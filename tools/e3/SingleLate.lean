import tools.e3.SingleLive
import BitRace.Replay.StripPower

/-! 单次投影和平方幂分支共享同一字。所有整除总指数的前缀都避开正负一。 -/
namespace BitRace.Replay.Composite.SingleLate

open BitRace.PlusTrace.EuclidStrip
open BitRace.ShortOrder BitRace.Marked.MontGuard BitRace.EF.Criterion LiveReuse

variable {t i c m d : ℕ}

def depth (t d : ℕ) := 8*t-d-1
def oddPart (n : ℕ) := (n+1)/4

theorem data (h : Period t) (hd : 12 ∣ d) (hl : d ≤ 2*t) :
    let n := input t
    let G := 3^(depth t d+1)
    n+1=4*oddPart n ∧ n%4=3 ∧ Odd (oddPart n) ∧
    n=3^(depth t d+1+d)*4358144962+1 ∧ n < (4*G)^3 ∧
    via n 0 (oddPart n) G = true := by
  intro n G
  have ht := h.big
  have he : depth t d+1 = 8*t-d := by unfold depth;omega
  have sh : Shape G (2179072481*3^d) n := by unfold G;rw [he];exact h.shape hd hl
  have hn : n%8 = 3 := h.eight
  refine ⟨by unfold oddPart;omega,by omega,Nat.odd_iff.mpr (by unfold oddPart;omega),?_,?_,?_⟩
  · unfold n input
    rw [he, Nat.sub_add_cancel (by omega : d ≤ 8*t),mul_comm 4358144962]
  · have := sh.range.2
    exact lt_of_lt_of_le (by omega : n < (4*G)^2)
      (Nat.pow_le_pow_right (by unfold G;positivity) (by decide))
  · simp only [via,dite_eq_left (by omega : 0 < n),show 2^(0+2) = 4 by decide,sh.clear,
      Bool.false_eq_true,ite_false,ite_true]

def Miss (n a : ℕ) := ∀ e : ℕ, e ∣ n-1 → (a:ZMod n)^e ≠ 1 ∧ (a:ZMod n)^e ≠ -1

theorem miss {n a : ℕ} (h : (a:ZMod n)^(2*(n-1)) ≠ 1) : Miss n a := by
  intro e he
  obtain ⟨k,hk⟩ := he
  have no : ((a:ZMod n)^e)^2 ≠ 1 := by
    intro eq
    apply h
    rw [hk,← mul_assoc,mul_comm 2 e,pow_mul,pow_mul,eq,one_pow]
  constructor <;> intro eq <;> apply no <;> rw [eq] <;> norm_num

theorem layers {n a w k : ℕ} (h : Miss n a) (he : n-1=w*3^k) :
    ∀ j ≤ k, ((a:ZMod n)^w)^(3^j) ≠ 1 ∧ ((a:ZMod n)^w)^(3^j) ≠ -1 := by
  intro j hj
  rw [← pow_mul]
  exact h _ (by rw [he];exact Nat.mul_dvd_mul_left _ (pow_dvd_pow 3 hj))

private theorem result {n a r u v : ℕ} (yes : via n 0 u (3^(r+1)) = true)
    (last : ((a:ZMod n)^(v*3^r))^(3^(d+1)) ≠ 1) :
    Single.test n a 0 u 3 r d v = false := by
  simp only [Single.test,yes,Single.probePower,last,and_false,decide_false,Bool.and_false]

private theorem initial {n a w k : ℕ} (ha : Miss n a) (he : n-1=w*k) :
    (a:ZMod n)^w ≠ 1 := (ha w (by rw [he];exact dvd_mul_right _ _)).1

private theorem factor {n r v : ℕ} (eq : n=3^(r+1+d)*v+1) :
    n-1=v*3^r*3^(d+1) := by
  rw [eq,Nat.add_sub_cancel,mul_assoc,← pow_add,show r+1+d = r+(d+1) by omega,mul_comm v]

theorem projected {a : ℕ} (h : Period t) (ha : Miss (input t) a) (hd : 12 ∣ d) (hl : d ≤ 2*t) :
    let n := input t
    let r := depth t d
    let x := (a : ZMod n)^(4358144962*3^r)
    via n 0 (oddPart n) (3^(r+1)) = true ∧ x ≠ 1 ∧
    (∀ j ≤ d+1, x^(3^j) ≠ 1 ∧ x^(3^j) ≠ -1) ∧
    Single.test n a 0 (oddPart n) 3 r d 4358144962 = false := by
  intro n r x
  obtain ⟨_,_,_,eq,_,yes⟩ := data h hd hl
  have he : n-1=4358144962*3^r*3^(d+1) := factor eq
  have all := layers ha he
  have no : x ≠ 1 := initial ha he
  refine ⟨yes,no,all,?_⟩
  exact result (d:=d) (v:=4358144962) yes (all (d+1) le_rfl).1

private theorem factorSquare (t v : ℕ) :
    v*3^(8*t)+1-1=(3^(4*t))^2*v := by
  rw [Nat.add_sub_cancel,← pow_mul,show 4*t*2=8*t by ring,mul_comm]

private theorem product (T v : ℕ) : T^2*v=T*v*T := by ring

theorem square {a : ℕ} (h : Period t) (ha : Miss (input t) a) :
    let n := input t
    let T := 3^(4*t)
    let x := (a:ZMod n)^(T*4358144962)
    n-1=T^2*4358144962 ∧ 4358144962 < T ∧ x ≠ 1 ∧ x^T ≠ 1 ∧
      ∀ j ≤ 4*t, x^(3^j) ≠ 1 ∧ x^(3^j) ≠ -1 := by
  intro n T x
  have he : n-1=T^2*4358144962 := factorSquare t 4358144962
  have ht := h.big
  have eq : n-1=T*4358144962*3^(4*t) := he.trans (product T _)
  have all := layers ha eq
  exact ⟨he,lt_of_lt_of_le (by decide : 4358144962 < 3^21)
    (Nat.pow_le_pow_right (by decide) (by omega : 21 ≤ 4*t)),
    initial ha eq,(all _ le_rfl).1,all⟩

theorem family (hm : 131072 ≤ m) (b : ℕ) :
    ∃ t, Period t ∧ b ≤ (input t).size ∧ ¬ (input t).Prime ∧
      (∀ p, 0 < p → p < 65537 → Nat.Coprime p (input t)) ∧
      ∀ i < 8, ∃ z, Bad m (input t) z ∧ (Marked.base z).Coprime (input t) ∧
        (value (input t) z).Coprime (input t) ∧ Marked.base z%64/8 = i ∧
        Miss (input t) (value (input t) z) := by
  obtain ⟨t,ht,h⟩ := unbounded (m+b)
  have := h.large
  refine ⟨t,h,by omega,h.composite,fun _ => h.coprime,fun _ hi => ?_⟩
  obtain ⟨z,bad,raw,unit,gate,fail⟩ := live h hm (by omega) hi
  exact ⟨z,bad,raw,unit,gate,miss fail⟩

end BitRace.Replay.Composite.SingleLate
