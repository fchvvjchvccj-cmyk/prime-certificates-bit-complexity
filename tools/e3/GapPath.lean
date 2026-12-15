import tools.e3.LastWord
import BitRace.Replay.Composite.PrefixTrace

/-! 后端只在主幂成功的漏筛合数指定短字上需要满足下述有偿条件。 -/
namespace BitRace.Replay.Composite.Spaced

open BitRace.EF.Criterion BitRace.EF.Criterion.Shared ShortWord

variable {m d n p a : ℕ} {T : Block}

theorem shared (ha : 1 < a) (hb : a < n) (h₁ : a^(n-1)%n = 1)
    (h₂ : p ≤ orderOf (a : ZMod n)) (h₃ : orderOf (a : ZMod n)^3 ≤ n)
    (hT : valid T) (he : mass T = n-1) :
    let v := solve n a false T
    v.ok = true ∧ p ≤ v.e ∧ v.e^3 ≤ n ∧ p ≤ 2^v.powers ∧ check n a T = false := by
  have hn := ha.trans hb
  have h : a^mass T ≡ 1 [MOD n] := by
    rw [he,Nat.ModEq,Nat.mod_eq_of_lt hn,h₁]
  have hv := shared_order hT hn (by omega : 0 < a) (k := false) h
  rw [Nat.mod_eq_of_lt hb] at hv
  have hd : (solve n a false T).e^3 ≤ n := by rw [hv.2]; exact h₃
  have hl : p ≤ (solve n a false T).e := hv.2.symm ▸ h₂
  refine ⟨hv.1,hl,hd,hl.trans (cover hT _ _),?_⟩
  unfold check
  split
  · simp [hd.not_gt]
  · rfl

theorem wide_barrier {K k : ℕ} [NeZero K] [NeZero m] {V : Type} [Fintype V]
    (P : Prefix.Live d K (guard m) V)
    (e : Addr (Dyadic.Core K ((Screen.Reg m × Sparse.Phase) × Alternating.Q) (Prefix.State d V) ⊕
      OddPlan.Extra) ≃ Fin (k+1))
    (hK : 13764 ≤ K) (hd : 0 < d) (M start : ℕ) (hM : 0 < M)
    (paid : ∀ n : ℕ, start ≤ n.size → n%2 = 1 → ¬ n.Prime →
      Dyadic.blocked (guard m) n = false → Dyadic.hit n = false →
      d ≤ width n.size →
      Prefix.high d (width n.size) (2^width n.size-1) ≠ List.replicate d false →
      (2^width n.size)^(n-1)%n = 1 →
      ∃ T c, valid T ∧ mass T = n-1 ∧
        (solve n (2^width n.size) false T).powers * n.size^2 ≤
          M * ((Prefix.backend P).tree n).time (List.replicate (width n.size) true ++ c))
    (C : ℕ) : ¬ Handoff.E3 ((Dyadic.plan (Prefix.backend P)).plan.machine e) C := by
  intro h
  obtain ⟨b,_,hcap⟩ := (slack_exact (Prefix.backend P) e hK C).mp h
  obtain ⟨p,n,hl,hi,_,ho,hn,hb,_,hh,_,ha,hx,hy,hr,hu⟩ :=
    family m 1 (start+b+8*d+C+2^M+65) (by decide)
  have hpos : 0 < 2^M := by positivity
  have hw : d ≤ width n.size := by unfold width; omega
  obtain ⟨T,c,hv,hm,ht⟩ := paid n (by omega) ho hn hb hh hw
    (Alternating.survives hd hw) hy
  have hh' := (shared ha hx hy hr hu hv hm).2.2.2.1
  have hf := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((show 2^M < p by omega).trans_le hh')
  have hu' := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hf.le).trans ht) hM
  obtain ⟨z,hz,hz'⟩ := ((Prefix.backend P).tree n).dominated
    (List.replicate (width n.size) true ++ c)
  have hx' := hcap n ho (by omega) hn hb hh z hz
  rw [Tree.time_ticks hz] at hz'
  have hv' := (CM.V_le_U n.size).trans (CM.U_le_square (by omega))
  unfold Dyadic.setup at hx'
  omega

theorem six_barrier {K k : ℕ} [NeZero K] [NeZero m] {V : Type} [Fintype V]
    (P : Monotone.Live d K (guard m) V)
    (e : Addr (Dyadic.Core K ((Screen.Reg m × Sparse.Phase) × Alternating.Q) (Monotone.State d V) ⊕
      OddPlan.Extra) ≃ Fin (k+1))
    (hK : 13764 ≤ K) (hd : 7 ≤ d) (M start : ℕ) (hM : 0 < M)
    (paid : ∀ n i : ℕ, start ≤ n.size → n%2 = 1 → ¬ n.Prime →
      Dyadic.blocked (guard m) n = false → Dyadic.hit n = false →
      d ≤ width n.size → i < 2^width n.size →
      ¬ Monotone.banned (Prefix.high d (width n.size) i) →
      (1+i)^(n-1)%n = 1 →
      let z := Prefix.high (width n.size) (width n.size) i
      ∃ T c, valid T ∧ mass T = n-1 ∧
        (solve n (1+i) false T).powers * n.size^2 ≤
          M * ((Monotone.backend P).tree n).time (z ++ c))
    (C : ℕ) : ¬ Handoff.E3 ((Dyadic.plan (Monotone.backend P)).plan.machine e) C := by
  intro h
  obtain ⟨b,_,hcap⟩ := (slack_exact (Monotone.backend P) e hK C).mp h
  obtain ⟨p,n,i,hl,hi,_,ho,hn,hb,_,hh,_,hw,hz,hg,ha,hx,hy,hr,hu⟩ :=
    through m (start+b+C+2^M+65) hd
  have hpos : 0 < 2^M := by positivity
  obtain ⟨T,c,hv,hm,ht⟩ := paid n i (by omega) ho hn hb hh hw hz hg hy
  have hh' := (shared ha hx hy hr hu hv hm).2.2.2.1
  have hf := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((show 2^M < p by omega).trans_le hh')
  have hu' := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hf.le).trans ht) hM
  obtain ⟨z,hz,hz'⟩ := ((Monotone.backend P).tree n).dominated
    (Prefix.high (width n.size) (width n.size) i ++ c)
  have hx' := hcap n ho (by omega) hn hb hh z hz
  rw [Tree.time_ticks hz] at hz'
  have hv' := (CM.V_le_U n.size).trans (CM.U_le_square (by omega))
  unfold Dyadic.setup at hx'
  omega

/-- 任意合法整表，即使为合数特别挑选顺序，仍然有随输入位数增长的工作量。
    最后一项只计执行每个幂内动作一次的全宽扫描下界。 -/
theorem scan_limit (m b J C : ℕ) [NeZero m] (hd : 7 ≤ d) :
    ∃ n i : ℕ, b < n.size ∧ n%2 = 1 ∧ ¬ n.Prime ∧ Dyadic.blocked (guard m) n = false ∧
      Dyadic.hit n = false ∧ (∀ K, Dyadic.work K n = negative K n.size) ∧
      d ≤ width n.size ∧ i < 2^width n.size ∧
      ¬ Monotone.banned (Prefix.high d (width n.size) i) ∧
      (1+i)^(n-1)%n = 1 ∧ ∀ T, valid T → mass T = n-1 →
        let v := solve n (1+i) false T
        v.ok = true ∧ v.e^3 ≤ n ∧ check n (1+i) T = false ∧
        n.size ≤ 24*2^v.powers ∧
        ∀ N : ℕ, n.size ≤ J*N →
          CM.V n.size+C < v.powers*(16*J*N^2) := by
  obtain ⟨p,n,i,hl,hi,he,ho,hn,hb,_,hh,hk,hw,hz,hg,ha,hx,hy,hr,hu⟩ :=
    through m (b+C+2^J+65) hd
  have hpos : 0 < 2^J := by positivity
  have hs : n.size ≤ 24*p := by
    apply Nat.size_le.mpr
    rw [he,six]
    have hh' := geom (by decide : 1 < 6^8) p
    have hv : (6^8)^p ≤ 2^(24*p) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    omega
  refine ⟨n,i,by omega,ho,hn,hb,hh,hk,hw,hz,hg,hy,fun T hv hm => ?_⟩
  obtain ⟨hok,_,hlow,hpow,hno⟩ := shared ha hx hy hr hu hv hm
  refine ⟨hok,hlow,hno,hs.trans (Nat.mul_le_mul_left 24 hpow),fun N hN => ?_⟩
  have hf := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((show 2^J < p by omega).trans_le hpow)
  have hbill : 16*n.size^2 ≤ (solve n (1+i) false T).powers*(16*J*N^2) := by
    calc
      _ ≤ 16*(J*N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN 2)
      _ = J*(16*J*N^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hf.le
  have hv' := (CM.V_le_U n.size).trans (CM.U_le_square (by omega))
  have hsq : n.size ≤ n.size^2 := Nat.le_self_pow (by decide) _
  omega

#print axioms scan_limit
#print axioms shared
#print axioms six_barrier
#print axioms wide_barrier

end BitRace.Replay.Composite.Spaced
