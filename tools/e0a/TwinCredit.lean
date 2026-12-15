import BitRace.Replay.NormTwinRoot
import BitRace.Replay.NormTwinMachine
import RaceCreditSum

/-! 一个识别结果同时满足第十六轮的两项有效性义务。 -/
namespace BitRace.NormOrbit.Twin
open OrbitEnd OrbitEnd.Credit Replay EF.Criterion.Sweep

variable {n h : ℕ}

theorem packet (hp : h.Prime) (o : Orbit n h) (dv : h/2 ∣ 9) :
    Packet.Valid n 9 ⟨h,true⟩ := by
  have e : n^9 ≡ 1 [MOD h] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
    obtain ⟨j,hj⟩ := dv
    rw [hj,pow_mul,o.period.pow_eq_one,one_pow]
  refine ⟨hp,⟨⟨hp.one_lt,o.cop,?_⟩,?_⟩,fun _ => e⟩
  · intro p pr dp
    obtain ⟨i,hi,t⟩ := o.all p pr dp
    exact ⟨i,o.period.eq_orderOf ▸ hi,t.symm⟩
  · change n^(2*9) ≡ 1 [MOD h]
    rw [mul_comm,pow_mul]
    simpa using e.pow 2

def packets : List Packet := [⟨7,true⟩,⟨19,true⟩]

theorem score : total packets=13 := by decide

theorem two (u : Orbit n 7) (v : Orbit n 19) : Good n 9 packets := by
  constructor
  · simp [Ordered,packets]
  intro a ha
  simp [packets] at ha
  rcases ha with rfl|rfl
  · exact packet (by decide) u (by decide)
  · exact packet (by decide) v (by decide)

theorem deliver (ok : hit n=true) : Good n 9 packets := by
  obtain ⟨u,v⟩ := success ok
  exact two u v

theorem interface {S : Type} (P : S → Cmd S) (go : Bool → S) (n : ℕ) (tree : Tree)
    (r : Runs P (go (hit n)) [] n.bits.reverse [] tree) :
    Runs (table P go) (.inl (.read .start)) n.bits [] [] (timed (price .start 0 n.bits) tree) ∧
      price .start 0 n.bits ≤ 4*n.size+2 ∧ (hit n=true → Good n 9 packets ∧ total packets=13) :=
  ⟨(run P go n r).1,(run P go n r).2,fun ok => ⟨deliver ok,score⟩⟩

end BitRace.NormOrbit.Twin
