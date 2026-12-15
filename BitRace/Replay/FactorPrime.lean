import BitRace.Replay.FactorLoop

/-! 当固定除数为素数幂时，试除循环真正得到精确的素数幂部分。
    分解的存在只用于证明停机，控制表不接收分解、指数或其他见证。 -/

namespace BitRace.Frame.Factor
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K N x y n t X : ℕ} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

variable {q j k v : ℕ}

theorem part (hq : q.Prime) (nv : ¬ q ∣ v) (le : k < j) :
    Nat.gcd (q^j) (q^k*v) = q^k ∧ ¬ q^j ∣ q^k*v := by
  have cp := hq.coprime_iff_not_dvd.mpr nv
  have g : Nat.gcd (q^j) (q^k*v) = q^k := by
    conv => lhs;arg 1;rw [show j=k+(j-k) by omega,pow_add]
    rw [Nat.gcd_mul_left,(cp.pow_left _).gcd_eq_one,mul_one]
  exact ⟨g,fun h => (Nat.pow_lt_pow_right hq.one_lt le).ne
    (g.symm.trans (Nat.gcd_eq_left h))⟩

def finishFrame (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (N n X q j k v : ℕ) :=
  sheet e d N (q^(k%j)*v) v n (q^k) 0 X

variable {S : Type} (exit : Digit K → S) (L : S → Cmd S)
    {u a b : Bits} {tree : Tree}

theorem factor (hq : q.Prime) (hj : 0 < j) (room : q^j < 2^K)
    (ho : Odd n) (hn : 1 < n) (fit : n < (2^K)^N)
    (eq : n-1=q^k*v) (nv : ¬ q ∣ v)
    (r : Runs L (exit (digit K (q^(k%j)))) u (stack (finishFrame e d N n X q j k v) a) b tree) :
    Runs (table e d exit L) (loc exit (.enter false (start (digit K (q^j))))) u
      (stack (Frame.ready e d N n X) a) b (timed (bill K N (k/j)) tree) := by
  have pos := hq.pos
  have full : (digit K (q^j)).val=q^j := Nat.mod_eq_of_lt room
  have le := Nat.mod_lt k hj
  have small : (digit K (q^(k%j))).val=q^(k%j) :=
    Nat.mod_eq_of_lt ((Nat.pow_lt_pow_right hq.one_lt le).trans room)
  obtain ⟨g,miss⟩ := part hq nv le
  have parts : q^(k%j)*(q^j)^(k/j)=q^k := by
    rw [← pow_mul,← pow_add,Nat.mod_add_div]
  apply execute exit L (m := digit K (q^(k%j))) (z := q^(k%j)*v)
    (by rw [full];positivity) ho hn fit
  · rw [eq,full,← mul_assoc,mul_comm _ (q^(k%j)),parts]
  · rwa [full]
  · rw [small,full,g]
  · rw [candidate,small,full,parts,Nat.mul_div_cancel_left _ (by positivity)]
    exact r

theorem exists_factor (hq : q.Prime) (hn : 1 < n) :
    ∃ k v, n-1=q^k*v ∧ ¬ q ∣ v ∧ 0 < v ∧ k < n.size := by
  obtain ⟨k,v,nv,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show n-1≠0 by omega) q hq.ne_one
  have pv := Nat.pos_of_ne_zero (show v≠0 by rintro rfl;exact nv (dvd_zero _))
  have less : 2^k ≤ n := (Nat.pow_le_pow_left hq.two_le _).trans
    ((Nat.le_mul_of_pos_right (q^k) pv).trans (eq.symm.le.trans (Nat.sub_le n 1)))
  exact ⟨k,v,eq,nv,pv,Nat.lt_size.mpr less⟩

theorem unique (hq : q.Prime) {k' v' : ℕ}
    (eq : q^k*v=q^k'*v') (a : ¬ q ∣ v) (b : ¬ q ∣ v') : k=k' ∧ v=v' := by
  have le {i j x y : ℕ} (h : q^i*x=q^j*y) (bad : ¬ q ∣ x) : j ≤ i := by
    by_contra! lt
    have dv : q^(i+1) ∣ q^i*x :=
      h.symm ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow q lt) _
    rw [pow_succ] at dv
    exact bad ((Nat.mul_dvd_mul_iff_left (pow_pos hq.pos _)).mp dv)
  have kk := Nat.le_antisymm (le eq.symm b) (le eq a)
  subst k'
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos _) eq⟩

end BitRace.Frame.Factor
