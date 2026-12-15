import RaceCreditPrice

/-! 上游同时给出真实时钟和所采用的模数。只对独占完整调用的部分收费。 -/
namespace BitRace.OrbitEnd.Credit

def paid (L : List Call) := total (L.map Call.packet)
def budget (b : ℕ) := 16*b^2/25

inductive Schedule (b : ℕ) : List Call → ℕ → Prop where
  | done (t : ℕ) : Schedule b [] t
  | next {c : Call} {L : List Call} {t u : ℕ} (full : c.Full b) (rest : Schedule b L u)
      (clock : c.bill+u≤t) : Schedule b (c::L) t

namespace Schedule
variable {b K d t u : ℕ} {L : List Call}

theorem linear (path : Schedule b L t) : 48*b*paid L ≤ t := by
  induction path with
  | done => simp [paid,total]
  | @next c L t u full _ clock ih =>
    change 48*b*(c.packet.points+paid L) ≤ t
    rw [mul_add]
    exact (Nat.add_le_add (c.floor full) ih).trans clock

theorem quadratic (path : Schedule b L t) (cap : ∀ c ∈ L, c.block ≤ K) :
    12*b^2*paid L ≤ K*t := by
  induction path with
  | done => simp [paid,total]
  | @next c L t u full _ clock ih =>
    change 12*b^2*(c.packet.points+paid L) ≤ K*t
    rw [mul_add]
    have tail := ih fun v hv => cap v (List.mem_cons_of_mem _ hv)
    apply (Nat.add_le_add (c.blocks full (cap _ List.mem_cons_self)) tail).trans
    rw [←mul_add]
    exact Nat.mul_le_mul_left _ clock

theorem capShare (path : Schedule b L t) (hb : 0<b) (fast : t≤budget b) :
    75*paid L ≤ b := by
  have hh := path.linear.trans fast
  have hu := Nat.div_mul_le_self (16*b^2) 25
  apply Nat.le_of_mul_le_mul_left _ hb
  unfold budget at hh
  nlinarith only [hh,hu]

theorem capCount (path : Schedule b L t) (cap : ∀ c ∈ L, c.block≤K)
    (hb : 0<b) (fast : t≤budget b) : 75*paid L ≤ 4*K := by
  have hh := (path.quadratic cap).trans (Nat.mul_le_mul_left _ fast)
  have hu := Nat.mul_le_mul_left K (Nat.div_mul_le_self (16*b^2) 25)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hb 2)
  unfold budget at hh
  nlinarith only [hh,hu]

theorem mix (path : Schedule b L t) (cap : ∀ c ∈ L, c.block≤K)
    (hb : 0<b) (fast : t≤budget b) (need : b*d≤paid L+u) :
    b*d ≤ u + min (b/75) (4*K/75) := by
  have := path.capShare hb fast
  have := path.capCount cap hb fast
  omega

theorem fullCost (path : Schedule b L t) (need : b*d≤paid L) :
    48*d*b^2 ≤ t := by
  rw [show 48*d*b^2=48*b*(b*d) by ring]
  exact (Nat.mul_le_mul_left _ need).trans path.linear

theorem fixedCost (path : Schedule b L t) (cap : ∀ c ∈ L, c.block≤K)
    (need : b*d≤paid L) : 12*d*b^3 ≤ K*t := by
  rw [show 12*d*b^3=12*b^2*(b*d) by ring]
  exact (Nat.mul_le_mul_left _ need).trans (path.quadratic cap)

end Schedule
end BitRace.OrbitEnd.Credit
