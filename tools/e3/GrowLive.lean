import tools.e3.GrowBound

/-! 在一个模数上同时实现增长试除表落空、每个目标类到达和小底数失败。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing

open DeepHalf
variable {n p m a d t r b x M L : ℕ}

structure Stress (M x n p m : ℕ) : Prop where
  trap : Trap n p m
  first : First n p
  wheel : x.Coprime n
  res : x ∣ n-1
  all : ∀ i < 8, ∃ z, Late M n i z
  fails : ∀ a : ℕ, 1 < a → a ≤ 1024 → a.Coprime n ∧ a^(n-1)%n ≠ 1 ∧ SingleLate.Miss n a

theorem stress (hm : 131072 ≤ M) (sz : M ≤ n.size) (h : Trap n p m)
    (dv : x ∣ m) (least : First n p) : Stress M x n p m :=
  ⟨h,least,Nat.Coprime.of_dvd_left dv h.wheel,dv.trans h.residue,
    fun _ hi => h.live hm sz hi,fun _ => small_base h⟩

theorem unconditional (hm : 131072 ≤ M) (hx : 0 < x) (b : ℕ) :
    ∃ n p m, b ≤ n.size ∧ Stress M x n p m ∧ ∀ d, 1 < d → d ≤ n.size/10 → ¬ d ∣ n := by
  obtain ⟨p,m,s,dv,gt⟩ := seed hx (M+b)
  obtain ⟨n,lo,up,h,d⟩ := linear s
  exact ⟨n,p,m,by omega,stress hm (by omega) h dv d,fun _ a _ => d.skip a (by omega)⟩

theorem jacobsthal (bound : Quadratic) (hm : 131072 ≤ M) (hx : 0 < x) (b : ℕ) :
    ∃ n p m, b ≤ n.size ∧ Stress M x n p m ∧ ∀ d, 1 < d → d ≤ 2^(n.size/20) → ¬ d ∣ n := by
  obtain ⟨c,lim⟩ := use_bound bound
  obtain ⟨p,m,s,dv,gt⟩ := seed hx (2^(M+b+131072+4*c.size))
  have := Nat.lt_size.mpr gt.le
  obtain ⟨L,gap,room⟩ := lim p s.prime.pos
  obtain ⟨n,lo,up,h,d⟩ := exponential s gap room (by omega)
  exact ⟨n,p,m,by omega,stress hm (by omega) h dv d,fun _ a le => d.skip a (le.trans_lt up)⟩

open BitRace.EF.Criterion BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder

theorem Stress.chosen (h : Stress M x n p m) (f : Octant.Target 16384) :
    ∃ z, Late M n (target f n) z ∧ Octant.pick f n z = true ∧
      Dispatch.reached 16384 M n z ∧ rest n 3 < root n 3 := by
  obtain ⟨z,late⟩ := h.all (target f n) (f (MulDigit.digit 16384 n)).isLt
  exact ⟨z,late,pick late,late.bad.live,h.trap.fit⟩

end BitRace.Replay.Composite.DuoStop.Growing
