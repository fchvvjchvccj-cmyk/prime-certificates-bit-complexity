import BitRace.Replay.Composite.Power
import BitRace.EF.Criterion.PowerPacket

/-! 把 E3 的剩余区间接回 E0a 的整数盒。k>6 时实际包只有 k−6 个位置。 -/

namespace BitRace.EF.Criterion

open BitRace.Replay.Composite Window

variable {n q F y u k z r : ℕ}

abbrev ShortPacket (k z : ℕ) := (i : Fin (k - 6)) → Piece k z i.val

def ShortChecked (n F u : ℕ) (p : ShortPacket k z) : Prop :=
  ∀ i, (p i).valid n F u

theorem restrict_packet {p : Packet k z} (hp : Checked n F u p) :
    ∃ t : ShortPacket k z, ShortChecked n F u t := by
  let j : Fin (k - 6) → Fin (k - 2) := fun i => ⟨i.val, by omega⟩
  exact ⟨fun i => p (j i), fun i => hp (j i)⟩

theorem short_clear (hz : 4 * k < 2 ^ z) (hk : 6 ≤ k)
    (hf : (2 ^ z) ^ (k + 2) ≤ F) (hu : n = F * u + 1)
    {p : ShortPacket k z} (ht : ShortChecked n F u p) :
    ∀ x, 0 < x → x < (2 ^ z) ^ (k - 6) → F * x + 1 ∣ n → F * x + 1 < n → False := by
  intro x hx hr hv hl
  have h₀ : 1 < 2 ^ z := by omega
  let i : Fin (k - 6) := ⟨Nat.log (2 ^ z) x, Nat.log_lt_of_lt_pow hx.ne' hr⟩
  let a := p i
  have h : a.valid n F u := ht i
  have hr' : x < (2 ^ z) ^ (i.val + 1) := Nat.lt_pow_succ_log_self h₀ _
  have hl' : (2 ^ z) ^ i.val ≤ x := Nat.pow_log_le_self _ hx.ne'
  have he := band_root (by omega : 2 ≤ k) hz hf hu rfl h.2.1 hv hl' hr'
  have hd := (Polynomial.natDegree_sub_le (form a.pos) (form a.neg)).trans
    (max_le (degree_form _) (degree_form _))
  exact ((chart_sound hd h.2.2 hl' (Nat.le_sub_one_of_lt hr') he).resolve_left hl.not_ge) hv

/-- 优先使用平方、立方门槛。较大的 k 还可选择两个判别式与短包。 -/
def Screen (n F u k z : ℕ) : Prop :=
  n < (F + 1) ^ 2 ∨
  (n < F ^ 3 ∧ ¬ Hit F u 0) ∨
  (6 ≤ k ∧ 4 * k < 2 ^ z ∧ n < (2 ^ z) ^ (4 * k) ∧ (2 ^ z) ^ (k + 2) ≤ F ∧
    (¬ Hit F u 0) ∧ (¬ Hit F u 1) ∧ ∃ p : ShortPacket k z, ShortChecked n F u p)

theorem screen_sound (hq : q.Prime) (hu : n = q ^ (r + 1) * u + 1)
    (hw : PowerWitness n q r y) (h : Screen n (q ^ (r + 1)) u k z) : n.Prime := by
  rcases h with h | ⟨hc, hh⟩ | ⟨hk, hz, hn, hf, h₀, h₁, p, hp⟩
  · exact no_packet hq hu h hw
  · exact cubic_power hq hu hc hw hh
  · exact prefix_power hq hu hk hn hf hw h₀ h₁ (short_clear hz hk hf hu hp)

theorem screen_complete (hk : 2 ≤ k) (hz : 4 * k < 2 ^ z)
    (hn : n < (2 ^ z) ^ (4 * k)) (hf : (2 ^ z) ^ (k + 2) ≤ F)
    (hu : n = F * u + 1) (hp : n.Prime) : Screen n F u k z := by
  have hF : 0 < F := lt_of_lt_of_le (by positivity : 0 < (2 ^ z : ℕ) ^ (k + 2)) hf
  have hm (j : ℕ) : ¬ Hit F u j := fun h => (hit_sound hF hu h).2 hp
  by_cases hs : k ≤ 6
  · exact .inr (.inl ⟨scale_cubic (Nat.one_le_pow _ _ (by decide)) hs hn hf, hm 0⟩)
  obtain ⟨p,h⟩ := residue_complete hk hz hn hF hp u
  exact .inr (.inr ⟨by omega, hz, hn, hf, hm 0, hm 1, restrict_packet h⟩)

def Evidence (n q r u y k z : ℕ) : Prop :=
  q.Prime ∧ n = q ^ (r + 1) * u + 1 ∧ PowerWitness n q r y ∧ Screen n (q ^ (r + 1)) u k z

theorem evidence_sound (h : Evidence n q r u y k z) : n.Prime :=
  screen_sound h.1 h.2.1 h.2.2.1 h.2.2.2

theorem prime_iff_screen (hq : q.Prime) (hu : n = q ^ (r + 1) * u + 1)
    (hk : 2 ≤ k) (hz : 4 * k < 2 ^ z) (hn : n < (2 ^ z) ^ (4 * k))
    (hf : (2 ^ z) ^ (k + 2) ≤ q ^ (r + 1)) :
    n.Prime ↔ ∃ y, Evidence n q r u y k z := by
  constructor
  · intro hp
    obtain ⟨y,h⟩ := exact_exists hp (pow_pos hq.pos _) hu
    exact ⟨y,hq,hu,power_of_exact hq hp.one_lt h,screen_complete hk hz hn hf hu hp⟩
  · rintro ⟨y,h⟩
    exact evidence_sound h

end BitRace.EF.Criterion
