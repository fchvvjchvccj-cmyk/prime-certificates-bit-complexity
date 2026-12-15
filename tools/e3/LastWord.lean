import BitRace.Replay.Composite.Repunit
import BitRace.Replay.Composite.Prefix
import tools.e3.SharedPath

/-! 即使按高位先行并删除全零前缀，末字仍会引发无界的共享幂工作量。
    新增交替位筛后，这个特定家族会在读取选择前被排除。 -/
namespace BitRace.Replay.Composite.Alternating

open BitRace.EF.Criterion BitRace.EF.Criterion.Shared
open ShortWord

variable {p m d : ℕ} {T : Block}

theorem high_order (hp : p.Prime) (hl : 16 ≤ p) :
    let a := 2^width (R p).size
    1 < a ∧ a < R p ∧ p ≤ orderOf (a : ZMod (R p)) := by
  let w := width (R p).size
  let a := 2^w
  have hv : (R p).size ≤ 2*p := by
    apply Nat.size_le.mpr
    rw [pow_mul,show (2:ℕ)^2=4 by decide,← geom]
    omega
  have hw : w ≤ p-1 := by unfold w width; omega
  have ha : 1 < a := one_lt_pow₀ (by decide : 1 < 2) (by unfold w width; omega)
  have hs : a^2 < R p := by
    unfold a
    rw [← pow_mul,mul_comm,pow_mul,show (2:ℕ)^2=4 by decide]
    apply lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 4) hw)
    have he := geom p
    rw [show 4^p = 4^(p-1)*4 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at he
    have hh := lower (show 3 ≤ p by omega)
    have : 0 < 2^p := by positivity
    omega
  have hn : a < R p := by nlinarith
  refine ⟨ha,hn,?_⟩
  have hd : orderOf (a : ZMod (R p)) ∣ 2*p := ((power hp (by omega)).2 w).2
  by_contra! he
  have h₀ := Nat.pos_of_dvd_of_pos hd (by omega)
  have hc := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h₀ he)).symm
  have hh := power_one_iff.mp (orderOf_dvd_iff_pow_eq_one.mp (hc.dvd_of_dvd_mul_right hd))
  rw [Nat.ModEq,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt (by omega : 1 < R p)] at hh
  nlinarith

theorem last_shared (hp : p.Prime) (hl : 16 ≤ p) (hT : valid T)
    (he : mass T = R p-1) :
    let a := 2^width (R p).size
    let v := solve (R p) a false T
    v.ok = true ∧ p ≤ v.e ∧ v.e^3 ≤ R p ∧ p ≤ 2^v.powers ∧ check (R p) a T = false := by
  let a := 2^width (R p).size
  obtain ⟨ha,hb,hc⟩ := high_order hp hl
  have hn : 1 < R p := ha.trans hb
  obtain ⟨h₁,h₂⟩ := (power hp (by omega)).2 (width (R p).size)
  have h₃ : a^mass T ≡ 1 [MOD R p] := by
    rw [he,Nat.ModEq,Nat.mod_eq_of_lt hn]
    exact h₁
  have hv := shared_order hT hn (by omega : 0 < a) (k := false) h₃
  rw [Nat.mod_eq_of_lt hb] at hv
  have hd : (solve (R p) a false T).e^3 ≤ R p := by
    rw [hv.2]
    exact (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) h₂) 3).trans
      ((order_bound hl).trans (lower (by omega)).le)
  have hlow : p ≤ (solve (R p) a false T).e := hv.2.symm ▸ hc
  refine ⟨hv.1,hlow,hd,hlow.trans (cover hT _ _),?_⟩
  change check (R p) a T = false
  unfold check
  split
  · simp [hd.not_gt]
  · rfl

theorem survives {n : ℕ} (hd : 0 < d) (hw : d ≤ width n.size) :
    Prefix.high d (width n.size) (2^width n.size-1) ≠ List.replicate d false := by
  have ht : 0 < 2^width n.size := by positivity
  rw [ne_eq,Prefix.small hw (by omega : 2^width n.size-1 < 2^width n.size)]
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : width n.size-d < width n.size)
  omega

/-- 仅用原轮筛、稀疏筛和短字高位筛时，末字的有偿共享路径仍会超过任何固定余量。
    允许后端自行选择因子树的形状、次序和后续证书。 -/
theorem last_barrier {K k : ℕ} [NeZero K] [NeZero m] {V : Type} [Fintype V]
    (P : Prefix.Live d K (Dyadic.guard m) V)
    (e : Addr (Dyadic.Core K (Screen.Reg m × Sparse.Phase) (Prefix.State d V) ⊕
      OddPlan.Extra) ≃ Fin (k+1))
    (hK : 13764 ≤ K) (hd : 0 < d) (M start : ℕ) (hM : 0 < M)
    (paid : ∀ n : ℕ, start ≤ n.size → n%2 = 1 → ¬ n.Prime →
      Dyadic.blocked (Dyadic.guard m) n = false → Dyadic.hit n = false →
      d ≤ width n.size →
      Prefix.high d (width n.size) (2^width n.size-1) ≠ List.replicate d false →
      ∃ T c, valid T ∧ mass T = n-1 ∧
        (solve n (2^width n.size) false T).powers * n.size^2 ≤
          M * ((Prefix.backend P).tree n).time (List.replicate (width n.size) true ++ c))
    (C : ℕ) : ¬ Handoff.E3 ((Dyadic.plan (Prefix.backend P)).plan.machine e) C := by
  intro h
  obtain ⟨b,_,hcap⟩ := (slack_exact (Prefix.backend P) e hK C).mp h
  obtain ⟨p,hp,hl,_,hc⟩ := avoid m (start+b+8*d+C+2^M+65)
  have h₂ : 0 < 2^M := by positivity
  have hs : p < (R p).size := Nat.lt_size.mpr (lower (by omega)).le
  have ho : R p%2 = 1 := by have := residue (show 3 ≤ p by omega); omega
  have hn := composite (show 3 ≤ p by omega)
  have hw : d ≤ width (R p).size := by unfold width; omega
  obtain ⟨hb,_,hh⟩ := escapes (by omega) hc
  obtain ⟨T,c,hv,hm,ht⟩ := paid (R p) (by omega) ho hn hb hh hw (survives hd hw)
  have hh' := (last_shared hp (by omega) hv hm).2.2.2.1
  have hf := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((show 2^M < p by omega).trans_le hh')
  have hu := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hf.le).trans ht) hM
  obtain ⟨z,hz,hz'⟩ := ((Prefix.backend P).tree (R p)).dominated
    (List.replicate (width (R p).size) true ++ c)
  have hx := hcap (R p) ho (by omega) hn hb hh z hz
  rw [Tree.time_ticks hz] at hz'
  have hv' := (CM.V_le_U (R p).size).trans (CM.U_le_square (by omega))
  unfold Dyadic.setup at hx
  omega

#print axioms high_order
#print axioms last_shared
#print axioms survives
#print axioms last_barrier

end BitRace.Replay.Composite.Alternating
