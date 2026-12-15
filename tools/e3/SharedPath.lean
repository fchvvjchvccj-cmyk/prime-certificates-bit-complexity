import tools.e3.SlackPath
import BitRace.EF.Criterion.Balanced

/-! 只读使用 E0a 的 R0097。根幂通过时跟踪共享树实际保留的指数和拒绝费用。 -/
namespace BitRace.Replay.Composite.ShortWord

open BitRace.EF.Criterion BitRace.EF.Criterion.Shared BitRace.EF.Criterion.LargeOrder

variable {T : Block} {n a j : ℕ} {k : Bool}

/-- 共享树保留的指数整除任意消去指数。允许因子表中有重复的素因子。 -/
theorem minimum (hT : valid T) (hn : 1 < n) (ha : 0 < a)
    (ht : a^mass T ≡ 1 [MOD n]) (hj : a^j ≡ 1 [MOD n]) :
    (solve n (a%n) k T).e ∣ j := by
  induction T generalizing a k j with
  | atom q =>
    rw [solve]
    split
    · exact one_dvd _
    next h =>
      have he : orderOf (a : ZMod n) = q := by
        rcases (Nat.dvd_prime (show q.Prime from hT)).mp
            (orderOf_dvd_of_pow_eq_one (power_one_iff.mpr ht)) with he|he
        · have hu := pow_orderOf_eq_one (a : ZMod n)
          rw [he,power_one_iff,pow_one,Nat.ModEq,Nat.mod_eq_of_lt hn] at hu
          contradiction
        · exact he
      have hd := orderOf_dvd_of_pow_eq_one (power_one_iff.mpr hj)
      rw [he] at hd
      simp only [leaf]
      split_ifs <;> first | exact hd | exact one_dvd _
  | fork L R ih jh =>
    rw [solve]
    split
    · exact one_dvd _
    let y := a^mass R
    let l := solve n (y%n) k L
    have hy : y^mass L ≡ 1 [MOD n] := by rw [show y = a^mass R from rfl,← pow_mul,mul_comm]; exact ht
    have hs := solve_spec hT.1 hn (show 0 < y by unfold y; positivity) (k := k) (fun _ => hy)
    have hok : l.ok = true := hs.2.1.mpr hy
    have hl : l.e ∣ j := ih hT.1 (by unfold y; positivity) hy (by
      unfold y
      rw [← pow_mul,mul_comm,pow_mul]
      simpa using hj.pow (mass R))
    have hr : (a^l.e)^mass R ≡ 1 [MOD n] := right_known (hs.2.2 hok)
    have h₁ : (a^l.e)^(j/l.e) ≡ 1 [MOD n] := by rw [← pow_mul,Nat.mul_div_cancel' hl]; exact hj
    have hd := jh hT.2 (k := true) (by positivity) hr h₁
    simp only [Binary.value,← Nat.pow_mod]
    split
    · exact (Nat.mul_dvd_mul_left l.e hd).trans (dvd_of_eq (Nat.mul_div_cancel' hl))
    next h => exact (h hok).elim

theorem shared_order (hT : valid T) (hn : 1 < n) (ha : 0 < a)
    (ht : a^mass T ≡ 1 [MOD n]) :
    (solve n (a%n) k T).ok = true ∧ (solve n (a%n) k T).e = orderOf (a : ZMod n) := by
  have hs := solve_spec hT hn ha (k := k) (fun _ => ht)
  have hok := hs.2.1.mpr ht
  exact ⟨hok,Nat.dvd_antisymm (minimum hT hn ha ht (power_one_iff.mp (pow_orderOf_eq_one _)))
    (orderOf_dvd_of_pow_eq_one (power_one_iff.mpr (hs.2.2 hok).unit))⟩

theorem length_bound {l : List ℕ} (hl : ∀ q ∈ l, Nat.Prime q) (hd : 2^j ∣ l.prod) :
    j ≤ l.length := by
  induction l generalizing j with
  | nil =>
    have h := Nat.le_of_dvd (by simp : 0 < ([] : List ℕ).prod) hd
    simp only [List.prod_nil] at h
    have := Nat.lt_two_pow_self (n := j)
    simp; omega
  | cons q l ih =>
    have hq := hl q List.mem_cons_self
    have hr := fun p h => hl p (List.mem_cons_of_mem q h)
    rw [List.length_cons]
    rw [List.prod_cons] at hd
    by_cases he : q = 2
    · subst q
      cases j with
      | zero => omega
      | succ j =>
        rw [pow_succ'] at hd
        exact Nat.succ_le_succ (ih hr (Nat.dvd_of_mul_dvd_mul_left (by decide) hd))
    · have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h => he ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm)).pow_left j
      exact (ih hr (hc.dvd_of_dvd_mul_left hd)).trans (by omega)

theorem root_right (L R : Block) (hR : valid R) (ha : a ≠ 1) :
    nodes R ≤ (solve n a false (.fork L R)).powers := by
  have ht := count_nodes hR
  have hl : (mass R).log2 ≤ Binary.calls (mass R) := by
    have hc := calls_cover (mass R)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.log2_self_le (pos hR).ne').trans hc)
  rw [solve,ite_eq_right ha]
  simp only [Binary.count]
  split <;> simp only [join,lose] <;> omega

theorem plan_lower {l : List ℕ} (hc : Certified n l) (ha : a ≠ 1)
    (hl : 2 ≤ l.length) : l.length ≤ 2*(solve n a false (Shared.plan l)).powers := by
  let i := l.length/2
  have h := Nat.lt_size_self l.length
  have hs : 0 < l.length.size := Nat.size_pos.mpr (by omega)
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [hd,pow_succ] at h
  have hv := build_spec (l := l.drop i) (d := d)
    (fun q hq => hc.2 q (List.mem_of_mem_drop hq))
    (by rw [List.length_drop]; unfold i; omega)
    (by rw [List.length_drop]; unfold i; omega)
  have ht := root_right (n := n) (build d (l.take i)) _ hv.proven ha
  rw [hv.count,List.length_drop] at ht
  rw [Shared.plan,hd,build,ite_eq_right (by omega)]
  unfold i at ht
  omega

/-- 对每一个完整因子表的任意排列，右半树质量已迫使根处计算足够多次模乘。
    这里的次数下界与阶门槛的失败在同一条分支上实现。 -/
theorem slow_shared (m b h : ℕ) [NeZero m] :
    ∃ n a i : ℕ, b < n.size ∧ n = number a ∧ n%2 = 1 ∧ ¬ n.Prime ∧
      Dyadic.blocked (Dyadic.guard m) n = false ∧ Dyadic.hit n = false ∧
      (∀ K, Dyadic.work K n = Dyadic.longest K n.size) ∧
      i < 2^width n.size ∧ a = 1+i ∧ 12^3 ≤ n ∧
      ∀ l, Certified n l →
        let v := solve n a false (Shared.plan l)
        v.ok = true ∧ v.e = 12 ∧ h ≤ v.powers ∧ check n a (Shared.plan l) = false := by
  obtain ⟨a,n,hl,ha,hn,ho,hp,hb,hh,hc,⟨i,hi,he⟩,hu,hr,hg,hd⟩ :=
    together_high m (b+2*h+2)
  have hn' : 2 < n := by omega
  have ha' : a < n := by
    rw [hn]
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) a).trans_lt (big ha).1
  refine ⟨n,a,i,by omega,hn,ho,hp,hb,hh,hc,hi,he,hg,fun l hcert => ?_⟩
  have hlen := length_bound hcert.2 (by rw [hcert.1]; exact hd : 2^(b+2*h+2) ∣ l.prod)
  have hcost := plan_lower hcert (by omega : a ≠ 1) (by omega)
  have ht := planned hcert hn'
  have hm : a^mass (Shared.plan l) ≡ 1 [MOD n] := by
    rw [ht.value,hcert.1,Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1 < n),hu]
  have hv := shared_order ht.proven (by omega) (by omega : 0 < a) (k := false) hm
  rw [Nat.mod_eq_of_lt ha',hr] at hv
  exact ⟨hv.1,hv.2,by omega,by simp [check,ha',show 0 < a by omega,hv.2,show ¬n < 1728 by omega]⟩

/-- 每次全帧模乘若收取至少 b²/M，固定 M 无法用加性常数补救。
    只假设这台后端确实到达给定字的平衡树，且有相应的付费路径。 -/
theorem no_fixed_scan {m K k : ℕ} [NeZero K] [NeZero m] {V : Type} [Fintype V]
    (B : Dyadic.Backend K (Dyadic.guard m) V)
    (e : Addr (Dyadic.Core K (Screen.Reg m × Sparse.Phase) V ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (hK : 13764 ≤ K) (M start : ℕ) (hM : 0 < M)
    (paid : ∀ n a i : ℕ, start ≤ n.size → n = number a → ¬ n.Prime →
      Dyadic.blocked (Dyadic.guard m) n = false → Dyadic.hit n = false →
      i < 2^width n.size → a = 1+i → ∃ l, Certified n l ∧ ∃ c : Bits,
        (solve n a false (Shared.plan l)).powers * n.size^2 ≤
          M * (B.tree n).time (tape n i ++ c))
    (C : ℕ) : ¬ Handoff.E3 ((Dyadic.plan B).plan.machine e) C := by
  intro h
  obtain ⟨b,_,hcap⟩ := (slack_exact B e hK C).mp h
  obtain ⟨n,a,i,hl,hn,ho,hp,hb,hh,_,hi,he,_,hs⟩ := slow_shared m (start+b+C+65) M
  obtain ⟨l,hcert,c,ht⟩ := paid n a i (by omega) hn hp hb hh hi he
  have hw := (hs l hcert).2.2.1
  have hu := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right (n.size^2) hw).trans ht) hM
  obtain ⟨z,hz,hz'⟩ := (B.tree n).dominated (tape n i ++ c)
  have hx := hcap n ho (by omega) hp hb hh z hz
  rw [Tree.time_ticks hz] at hz'
  have hv := (CM.V_le_U n.size).trans (CM.U_le_square (by omega))
  unfold Dyadic.setup at hx
  omega

#print axioms no_fixed_scan
#print axioms shared_order
#print axioms plan_lower
#print axioms slow_shared

end BitRace.Replay.Composite.ShortWord
