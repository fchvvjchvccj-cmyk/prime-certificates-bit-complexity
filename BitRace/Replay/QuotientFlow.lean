import BitRace.Replay.QuotientTable

/-! Keep only residues modulo the input. An unavailable inverse is
never used silently: each pivot has to be a unit. -/
namespace BitRace.PowerClass.Scalar
open Polynomial Finset
variable {n h t b i : ℕ} {Q : ℤ[X]} {a : ℕ → ZMod n}

def Table (n h t b : ℕ) (a : ℕ → ZMod n) :=
  a 0 = 1 ∧ ∀ j < b,
    let pivot := ((period n h*(j+1):ℕ):ZMod n)
    IsUnit pivot ∧ a (j+1)*pivot =
      -∑ i ∈ range (j+1), a (j-i)*(moment n h t (i+1):ZMod n)

theorem mod_step (pos : 0 < h) (cop : n.Coprime h) (ok : Resolvent n h t Q) (j : ℕ) :
    (Q.reverse.coeff (j+1):ZMod n)*((period n h*(j+1):ℕ):ZMod n) =
      -∑ i ∈ range (j+1), (Q.reverse.coeff (j-i):ZMod n)*(moment n h t (i+1):ZMod n) := by
  have eq := congrArg (fun x : ℤ => (x:ZMod n)) (weighted pos cop ok j)
  simpa using eq

theorem Table.exact (table : Table n h t b a) (pos : 0 < h) (cop : n.Coprime h)
    (ok : Resolvent n h t Q) (le : i ≤ b) :
    a i = (Q.reverse.coeff i:ZMod n) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => rw [table.1,starts ok,Int.cast_one]
    | succ j =>
      obtain ⟨unit,rule⟩ := table.2 j le
      apply unit.mul_right_cancel
      rw [rule,mod_step pos cop ok]
      congr 1
      apply sum_congr rfl
      intro k _
      rw [ih (j-k) (by omega) (by omega)]

theorem prime_slots (hp : n.Prime) (pos : 0 < h) (cop : n.Coprime h)
    (small : h < n) (ok : Resolvent n h t Q) :
    Table n h t Q.natDegree (fun i => (Q.reverse.coeff i:ZMod n)) := by
  refine ⟨by simp only [starts ok,Int.cast_one],?_⟩
  intro j hj
  refine ⟨?_,mod_step pos cop ok j⟩
  have d := live pos cop
  have le : period n h * (j+1) < n := by
    have limit := Nat.mul_le_mul_left (period n h) hj
    rw [mul_comm (period n h) Q.natDegree,ok.2.1] at limit
    exact (limit.trans (Nat.totient_le h)).trans_lt small
  rw [ZMod.isUnit_iff_coprime,Nat.coprime_comm,hp.coprime_iff_not_dvd]
  exact Nat.not_dvd_of_pos_of_lt (by positivity) le

noncomputable def recover (b : ℕ) (a : ℕ → ZMod n) :=
  ∑ i ∈ range (b+1), C (a (b-i))*X^i

theorem recovered (pos : 0 < h) (cop : n.Coprime h)
    (ok : Resolvent n h t Q) (table : Table n h t Q.natDegree a) :
    recover Q.natDegree a = Q.map (Int.castRingHom (ZMod n)) := by
  conv_rhs => rw [Q.as_sum_range_C_mul_X_pow]
  rw [recover,Polynomial.map_sum]
  apply sum_congr rfl
  intro i hi
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [table.exact pos cop ok (Nat.sub_le _ _),coeff_reverse,revAt_le (Nat.sub_le _ _),
    Nat.sub_sub_self le,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X]
  rfl

end BitRace.PowerClass.Scalar


/-! The verifier checks the monic polynomial reconstructed modulo n,
its scalar value and the unit derivative. -/
namespace BitRace.PowerClass.Scalar
open Polynomial
variable {n h t c : ℕ} {Q : ℤ[X]}

def Test (n h t c : ℕ) :=
  let m := h.totient / period n h
  1 < h ∧ n.Coprime h ∧ c < n ∧ ∃ a : ℕ → ZMod n,
    Table n h t m a ∧ (recover m a).eval (c:ZMod n) = 0 ∧
    IsUnit ((recover m a).derivative.eval (c:ZMod n))

theorem check_eval (n c : ℕ) (Q : ℤ[X]) :
    (Q.map (Int.castRingHom (ZMod n))).eval (c:ZMod n) = ((Q.eval (c:ℤ):ℤ):ZMod n) := by
  have e : (c:ZMod n) = (Int.castRingHom (ZMod n)) (c:ℤ) := by simp
  rw [e,eval_map,eval₂_at_apply]
  rfl

theorem eval_test (n c : ℕ) (Q : ℤ[X]) :
    ((Q.map (Int.castRingHom (ZMod n))).eval (c:ZMod n) = 0 ∧
      IsUnit ((Q.map (Int.castRingHom (ZMod n))).derivative.eval (c:ZMod n))) ↔ Simple n c Q := by
  rw [check_eval,ZMod.intCast_zmod_eq_zero_iff_dvd,derivative_map,check_eval,Simple,unit]

theorem Test.passes (hit : Test n h t c) : Accept n h t c := by
  obtain ⟨hi,cop,lo,a,table,checks⟩ := hit
  have pos : 0 < h := by omega
  obtain ⟨Q,ok⟩ := exists_resolvent pos cop t
  rw [← exact_degree pos cop ok] at table checks
  rw [recovered pos cop ok table,eval_test] at checks
  exact accept_of_simple ok hi cop lo checks

theorem from_prime (hp : n.Prime) (low : h < n) (pass : Accept n h t c) :
    Test n h t c := by
  obtain ⟨hi,cop,lo,Q,ok,hit⟩ := reduced_of_prime hp pass
  have pos : 0 < h := by omega
  have tab := prime_slots hp pos cop low ok
  unfold Test
  dsimp only
  rw [← exact_degree pos cop ok]
  refine ⟨hi,cop,lo,_,tab,?_⟩
  rwa [recovered pos cop ok tab,eval_test]

theorem threshold_small (hb : 131072 ≤ n.size) : threshold n^2 < n := by
  rw [threshold,← pow_mul]
  refine lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (Nat.lt_succ_self (height n*2))) (Nat.lt_size.mp ?_)
  have step (j : ℕ) (hi : 18 ≤ j) : 2*(j+4) < 2^(j-1) := by
    induction j,hi using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [show j+1-1=j-1+1 by omega,pow_succ]
      omega
  have sm := (Focus.Sample.logarithm hb).1
  have e := (step _ sm).trans_le
    (Nat.lt_size.mp (show n.size.size-1<n.size.size by omega))
  have bound := (Focus.Sample.logarithm hb).2
  unfold height
  rcases le_total (n.size.size+4) 32 with lo|hi
  · rw [max_eq_left lo];omega
  · rw [max_eq_right hi]
    nlinarith [show 1 ≤ n.size.size^2 by exact one_le_pow₀ (by omega)]

end BitRace.PowerClass.Scalar


/-! Replace the scalar checks throughout the original graph without
changing its final orbit or its exponent-alignment requirements. -/
namespace BitRace.PowerClass.Scalar.Triangular
open Finset
variable {n t h k m : ℕ} {a : ℕ → ℕ} {L : Fin m → Edge}

def Leaf (n h t : ℕ) (a : ℕ → ℕ) :=
  (1 < h ∧ n.Coprime h ∧ period n h = h.totient) ∨ Test n h t (a h)

def Bridge (n h k t : ℕ) (a : ℕ → ℕ) (L : Fin m → Edge) :=
  Nat.gcd (period n h) (period n k) ∣ share n h k L ∧
  ∀ i, let e := L i
       0 < e.u ∧ e.u ∣ h ∧ 0 < e.v ∧ e.v ∣ k ∧ Leaf n (Nat.lcm e.u e.v) t a

def Valid (n t : ℕ) (a : ℕ → ℕ) : Shape → Prop
  | .leaf h => Leaf n h t a
  | .join l r _ L => Valid n t a l ∧ Valid n t a r ∧ Bridge n l.base r.base t a L

theorem leaf_old (ok : Leaf n h t a) : Entry n h t a :=
  ok.imp id Test.passes

theorem bridge_old (ok : Bridge n h k t a L) : Joint n h k t a L := by
  refine ⟨ok.1,?_⟩
  intro i
  obtain ⟨u,uh,v,vk,pass⟩ := ok.2 i
  exact ⟨u,uh,v,vk,leaf_old pass⟩

theorem sub {S : Shape} (ok : Valid n t a S) : Shape.Valid n t a S := by
  induction S with
  | leaf => exact leaf_old ok
  | join _ _ _ _ ih jh => exact ⟨ih ok.1,jh ok.2.1,bridge_old ok.2.2⟩

theorem keep {R : Plan n} (ok : R.Valid) (cap : limit (threshold n^2) R)
    (labels : Data n t a) (hp : n.Prime) (hb : 131072 ≤ n.size) :
    Valid n t a (Shape.erase R) := by
  have make (r) (d : Restricts n r) (small : r ≤ threshold n^2) : Leaf n r t a :=
    (labels _ d.1 d.2.1 small).imp id (from_prime hp (small.trans_lt (threshold_small hb)))
  induction R with
  | leaf h w => exact make h (Local.sound ok) cap
  | join l r m L ih jh =>
    rw [Shape.erase,Valid,Shape.base_erase,Shape.base_erase]
    refine ⟨ih ok.1 cap.1,jh ok.2.1 cap.2.1,ok.2.2.1,?_⟩
    intro i
    obtain ⟨u,uh,v,vk,pass⟩ := ok.2.2.2 i
    exact ⟨u,uh,v,vk,make _ (Local.sound pass) (cap.2.2 i)⟩

def Found (n t : ℕ) :=
  ∃ S : Shape, ∃ a : ℕ → ℕ, 2 ≤ n ∧ Valid n t a S ∧ n < S.base^2 ∧ Clean n S.base

theorem previous (ok : Found n t) : Scalar.Found n t := by
  obtain ⟨S,a,two,cert,high,clear⟩ := ok
  exact ⟨S,a,two,sub cert,high,clear⟩

theorem sound (ok : Found n t) : n.Prime := Scalar.sound (previous ok)

theorem available (hp : n.Prime) (hb : 131072 ≤ n.size) (ok : Ready n t) :
    Found n t := by
  obtain ⟨T,⟨two,valid,wide,fine⟩,cap,_⟩ := supply hp (by omega)
  obtain ⟨a,h⟩ := collect ok
  refine ⟨Shape.erase T,a,two,keep valid cap h hp hb,?_,?_⟩
  · rwa [Shape.base_erase]
  · rwa [Shape.base_erase]

end BitRace.PowerClass.Scalar.Triangular
