import tools.e3.DeepPeriodic
import tools.e3.DuoShort

/-! 对任意预先固定的系数模数，找到两个同余的标记字。可另行避开一个指定值。 -/
namespace BitRace.Replay.Composite.DuoStop

open BitRace.PlusTrace
variable {n a x p m i t c M b : ℕ}
open DeepHalf LiveReuse BitRace.Marked.MontGuard
variable {q L y r v : ℕ}

theorem size_window (pos : 0 < L) (hb : 8*(16*L) ≤ n.size) :
    ∃ k : ℕ, 4*L ≤ 2^(WordScan.width n.size+3)/3^k ∧
      2^(WordScan.width n.size+3)/3^k < 12*L := by
  let T := 2^(WordScan.width n.size+3)
  have ht : 4*L ≤ T := (Nat.lt_two_pow_self (n:=4*L)).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold WordScan.width;omega))
  let k := Nat.log 3 (T/(4*L))
  have p : 0 < 3^k := by positivity
  have lo : 3^k ≤ T/(4*L) := Nat.pow_log_le_self 3 (Nat.div_pos ht (by omega)).ne'
  have hi : T/(4*L) < 3^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hi
  refine ⟨k,(Nat.le_div_iff_mul_le p).mpr ?_,(Nat.div_lt_iff_lt_mul p).mpr ?_⟩
  · rw [mul_comm];exact (Nat.le_div_iff_mul_le (by omega : 0<4*L)).mp lo
  · exact ((Nat.div_lt_iff_lt_mul (by omega : 0<4*L)).mp hi).trans_eq (by ring)

theorem coefficient {T : ℕ} (ypos : 0 < y) (pos : 0 < L)
    (lo : 4*L ≤ T/y) (hi : T/y < 12*L) (r : ℕ)
    (ok : ℕ → Prop) (good : ∀ a, ok (a*y) ∨ ok ((a+L)*y)) :
    ∃ c : ℕ, 0<c ∧ c ≤ 16*L ∧ T < c*y ∧ c*y < 2*T ∧ c ≡ r [MOD L] ∧ ok (c*y) := by
  let a := (T/y/L+1)*L+r%L
  have hr := Nat.mod_lt r pos
  have h₁ := Nat.mul_div_le (T/y) L
  rw [mul_comm] at h₁
  have h₂ := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (T/y/L))
  rw [Nat.succ_mul] at h₂
  have range : T/y < a ∧ a+L ≤ 16*L ∧ a+L+1 ≤ 2*(T/y) := by
    unfold a;rw [add_mul,one_mul];omega
  have ha : a ≡ r [MOD L] := by
    unfold a Nat.ModEq
    rw [Nat.mul_add_mod_self_right,Nat.mod_mod]
  have pick : ∃ c, (c=a ∨ c=a+L) ∧ ok (c*y) := by
    rcases good a with h|h
    · exact ⟨a,.inl rfl,h⟩
    exact ⟨a+L,.inr rfl,h⟩
  obtain ⟨c,hc,ne⟩ := pick
  refine ⟨c,by omega,by omega,(Nat.div_lt_iff_lt_mul ypos).mp (by omega),?_,?_,ne⟩
  · have h := Nat.mul_le_mul_right y (by omega : c+1 ≤ 2*(T/y))
    rw [add_mul,one_mul,mul_assoc] at h
    have := Nat.div_mul_le_self T y
    omega
  · rcases hc with rfl|rfl
    · exact ha
    · exact (show a+L ≡ a [MOD L] by rw [Nat.ModEq,Nat.add_mod_right]).trans ha

theorem solve (hc : y.Coprime L) (hl : 0 < L) (v : ℕ) : ∃ r, r*y ≡ v [MOD L] := by
  have h := Nat.totient_pos.mpr hl
  refine ⟨v*y^(L.totient-1),?_⟩
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel h]
  simpa only [mul_one] using (Nat.ModEq.pow_totient hc).mul_left v

def period (p q : ℕ) := 64*p*(3*q)

theorem target_residue (hp : p.Prime) (big : 3 < p) (ho : Odd q) (cp : p.Coprime q)
    (k i R : ℕ) : ∃ r, ∀ c, c ≡ r [MOD period p q] →
    c*3^k ≡ 8*i+3 [MOD 64] ∧ c*3^k ≡ 2*R [MOD p] ∧ c ≡ 1 [MOD 3*q] := by
  have op := hp.odd_of_ne_two (by omega)
  have pc : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) big)
  have pc₀ : Nat.Coprime 64 p := (Nat.coprime_two_left.mpr op).pow_left 6
  have pc₁ : Nat.Coprime 64 q := (Nat.coprime_two_left.mpr ho).pow_left 6
  have pc₂ : Nat.Coprime (64*p) (3*q) :=
    ((by decide : Nat.Coprime 64 3).mul_right pc₁).mul_left (pc.mul_right cp)
  obtain ⟨s,hs⟩ := solve ((by decide : Nat.Coprime 3 64).pow_left k) (by decide) (8*i+3)
  obtain ⟨u,hu⟩ := solve (pc.symm.pow_left k) hp.pos (2*R)
  obtain ⟨a,ha,hb⟩ := Nat.chineseRemainder pc₀ s u
  obtain ⟨r,hr,hq⟩ := Nat.chineseRemainder pc₂ a 1
  refine ⟨r,fun c e => ?_⟩
  have h := (e.of_dvd (dvd_mul_right (64*p) (3*q))).trans hr
  exact ⟨(((h.of_dvd (dvd_mul_right _ _)).trans ha).mul_right _).trans hs,
    (((h.of_dvd (dvd_mul_left _ _)).trans hb).mul_right _).trans hu,
    (e.of_dvd (dvd_mul_left _ _)).trans hq⟩

end BitRace.Replay.Composite.DuoStop
