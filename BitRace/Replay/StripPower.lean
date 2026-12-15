import BitRace.Replay.SingleStrip
import RaceStripChoice

/-! 前驱侧把末 d+1 层的 q 进提升合并。局部测试只需要短投影、
    一次不等于一判断和最终回验。中间第一次变成一的位置只在证明中出现。 -/

namespace BitRace.PlusTrace.EuclidStrip.Single

open EF.Criterion Band Prefix PlusTrace.Cross

variable {n q r d a w s u v : ℕ}

def probePower (n a q w d : ℕ) : Bool :=
  let x := (a : ZMod n)^w
  decide (x ≠ 1 ∧ x^(q^(d+1)) = 1)

theorem before {x : ZMod n} (hne : x ≠ 1) (he : x^(q^(d+1)) = 1) :
    ∃ j ≤ d, x^(q^j) ≠ 1 ∧ x^(q^(j+1)) = 1 := by
  induction d with
  | zero => exact ⟨0,le_rfl,by simpa using hne,he⟩
  | succ d ih =>
    by_cases hh : x^(q^(d+1)) = 1
    · obtain ⟨j,le,t⟩ := ih hh
      exact ⟨j,le.step,t⟩
    exact ⟨d+1,le_rfl,hh,he⟩

theorem obtain_power (hn : 1 < n) (hq : q.Prime)
    (h : probePower n a q (v*q^r) d = true) : ∃ y, PowerWitness n q r y := by
  simp only [probePower,decide_eq_true_eq] at h
  obtain ⟨j,_,ne,yes⟩ := before h.1 h.2
  let : NeZero n := ⟨by omega⟩
  let y := (a:ZMod n)^(v*q^j)
  have comm (k : ℕ) : y^(q^(r+k)) = ((a:ZMod n)^(v*q^r))^(q^(j+k)) := by
    unfold y
    rw [← pow_mul,← pow_mul,pow_add,pow_add]
    ring_nf
  have main : y^(q^(r+1)) = 1 := by rw [comm,yes]
  have last : y^(q^r) ≠ 1 := by rw [show r = r+0 by rfl,comm]; exact ne
  have val : (y.val:ZMod n) = y := ZMod.natCast_zmod_val y
  have nz : y ≠ 0 := by
    intro e
    rw [e,zero_pow (by have := hq.pos;positivity)] at main
    have := congrArg ZMod.val main
    rw [ZMod.val_zero,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn] at this
    omega
  exact ⟨y.val,Nat.pos_of_ne_zero (fun z => nz ((ZMod.val_eq_zero _).mp z)),ZMod.val_lt y,
    power_one_iff.mp (by rw [val,main]), fun e => last (by rw [← val];exact power_one_iff.mpr e)⟩

theorem parameter (eq : n = q^(r+1+d)*v+1) :
    n-1 = v*q^r*q^(d+1) := by
  rw [eq,Nat.add_sub_cancel,show r+1+d = r+(d+1) by omega,pow_add]
  ring

theorem prime_probe (hp : n.Prime) (ha : 0<a) (lt : a<n)
    (eq : n-1 = w*q^(d+1)) :
    probePower n a q w d = true ↔ (a:ZMod n)^w ≠ 1 := by
  let : Fact n.Prime := ⟨hp⟩
  have nz : (a:ZMod n) ≠ 0 := fun e => Nat.not_dvd_of_pos_of_lt ha lt
    ((ZMod.natCast_eq_zero_iff _ _).mp e)
  simp only [probePower,decide_eq_true_eq,← pow_mul,← eq,ZMod.pow_card_sub_one_eq_one nz,and_true]

/-- 使用已核验的实际后继侧迹。不要求余因子 v 已分解。 -/
theorem via_power (hn : n+1=2^(s+2)*u) (h4 : n%4=3) (hu : Odd u)
    (hq : q.Prime) (ho : Odd q) (eq : n = q^(r+1)*v+1)
    {y : ℕ} (hit : PowerWitness n q r y) (hw : n < (2^(s+2)*q^(r+1))^3) :
    via n s u (q^(r+1)) = true ↔ n.Prime := by
  have pos : 0 < n := by omega
  have odd := Nat.odd_iff.mpr (show n%2=1 by omega)
  have uv : 0 < u := by obtain ⟨a,ha⟩ := hu;omega
  have use := fun right => disjoint (by positivity : 0 < 2^(s+2)) ⟨u,hn⟩ odd right hq
    ((Nat.coprime_two_left.mpr ho).pow_left _) eq hit hw
  simp only [via,dite_eq_left pos,fast _ uv]
  split
  next hs =>
    have : ¬ n.Prime := fun hpr => Bool.false_ne_true ((EuclidStrip.clear hpr).symm.trans hs)
    simp [this]
  next hs =>
    have pass := Bool.eq_false_iff.mpr hs
    split
    next ht =>
      subst s
      exact iff_of_true rfl ((use (four n)).mp pass)
    next =>
      rw [decide_eq_true_eq]
      refine ⟨fun ht => (use ?_).mp pass,fun hpr => gate hpr hn odd (pick_good hpr h4)⟩
      exact fun _ hd h₂ hv => forces (a := seed (pick n).1) (u := u) hd h₂ hv ht

def test (n a s u q r d v : ℕ) : Bool :=
  via n s u (q^(r+1)) && probePower n a q (v*q^r) d

theorem test_iff (hn : n+1=2^(s+2)*u) (h4 : n%4=3) (hu : Odd u)
    (hq : q.Prime) (ho : Odd q) (eq : n = q^(r+1+d)*v+1)
    (hw : n < (2^(s+2)*q^(r+1))^3) (ha : 0<a) (lt : a<n) :
    test n a s u q r d v = true ↔ n.Prime ∧ (a:ZMod n)^(v*q^r) ≠ 1 := by
  have he : n = q^(r+1)*(q^d*v)+1 := by rw [eq,pow_add _ (r+1),mul_assoc]
  have h (hit : probePower n a q (v*q^r) d = true) :
      via n s u (q^(r+1)) = true ↔ n.Prime := by
    obtain ⟨y,good⟩ := obtain_power (by omega : 1 < n) hq hit
    exact via_power hn h4 hu hq ho he good hw
  rw [test,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨pass,hit⟩
    have hp := (h hit).mp pass
    exact ⟨hp,(prime_probe hp ha lt (parameter eq)).mp hit⟩
  · rintro ⟨hp,no⟩
    have hit := (prime_probe hp ha lt (parameter eq)).mpr no
    exact ⟨(h hit).mpr hp,hit⟩

end BitRace.PlusTrace.EuclidStrip.Single
