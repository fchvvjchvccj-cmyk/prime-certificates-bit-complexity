import tools.e3.PowerExample

/-! 固定五列段若从原标记连续平方，长度越过 K/9 时在无界族上没有足够预算。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride Early BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open Focus EF.Criterion.MulDigit EF.Criterion.Mont Ternary
variable {K M m : ℕ} {Q : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {ext : Mont.Ext K}
    {D : Scout e ext M Q} {T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S}
    {hk : 16384 ≤ K} {hm : 8*K ≤ M}
    {P : OddPlan (Ternary.Front (Coin.Place K M Q S))}

open BitRace.Marked.MontGuard

theorem persistence (hb : 103 ∣ b) (pos : 0 < b) (K j : ℕ) (c : Bool) :
    let n := ones b
    let v := decode n ((2^K)^limbs n.size K) (Marked.base [c])
    ¬ v^(2^j) ≡ 1 [MOD n] ∧ ¬ v^(2^j)+1 ≡ 0 [MOD n] := by
  let n := ones b
  have odd := odd_ones pos
  have unit := ((Nat.coprime_two_left.mpr odd).pow_left K).pow_left (limbs n.size K)
  have h := represented (x:=Marked.base [c]) odd.pos unit
  rw [← pow_mul] at h
  have eq := persists hb c h j
  rw [pow_mul] at eq
  exact eq

theorem long_segment {L : ℕ} (hk : 16384 ≤ K) (hb : 8*K ≤ b)
    (large : 45*L*K ≤ b) (length : K < 9*L) :
    CM.V b ≤ Coin.allowance K b 0 + fiveCost K (limbs b K) L := by
  let N := limbs b K
  have cap : b+2 ≤ K*N := (layout hk hb).2.1
  have many : 45*L ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < K)
    rw [mul_comm N]
    omega
  have lo : 9*L*(N-5) ≥ b := by
    have e : N-5+5=N := by omega
    have a := Nat.mul_le_mul_right N length
    have c := congrArg (fun t => 9*L*t) e
    nlinarith only [cap,many,a,c]
  have size : 2*b^2 ≤ 3 * fiveCost K N L := by
    have bound := Nat.mul_le_mul (show b ≤ K*N by omega) lo
    have s : L*N ≤ 2*((L*N+1)/2) := by omega
    have t := Nat.mul_le_mul_right (K*(N-5)) s
    unfold fiveCost
    linarith only [bound,t,Nat.zero_le (K*N*(9*L*(N-5))),Nat.zero_le ((L*N+1)/2*(N-5)),
      Nat.zero_le ((L*N+1)/2),Nat.zero_le K,Nat.zero_le L]
  have rent := rent_floor K b 0
  have : 13*b ≤ Coin.allowance K b 0 := by omega
  change 2*b^2 ≤ 3 * fiveCost K (limbs b K) L at size
  have := CM.U_upper b
  have := CM.V_le_U b
  omega

theorem forced (B M : ℕ) : ∃ b, B < b ∧ M ≤ (ones b).size ∧ 131072 ≤ b ∧
    Odd (ones b) ∧ ¬ (ones b).Prime ∧ ¬ Power.rejects (ones b) ∧ ¬ Ternary.near (ones b) ∧
    (ones b).Coprime 111546435 ∧
    (∀ x, 0 < x → x ≤ 27 → x.Coprime (ones b)) ∧ 103 ∣ b := by
  let i := B+M+131072
  let b := 103^i
  have hi : i < b := Nat.lt_pow_self (by decide : 1 < (103:ℕ))
  have lb : B < b ∧ M ≤ b ∧ 131072 ≤ b ∧ i ≠ 0 := by unfold i at *;omega
  have div : 103 ∣ b := dvd_pow_self 103 lb.2.2.2
  have comp : ¬ b.Prime := by
    intro pr
    have := (Nat.dvd_prime pr).mp div
    omega
  have low (x : ℕ) (hx : 0 < x) (le : x ≤ 102) : x.Coprime b :=
    ((by decide : Nat.Prime 103).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hx (by omega))).symm.pow_right i
  exact ⟨b,lb.1,by rw [size_ones];omega,lb.2.2.1,odd_ones (by omega),
    not_prime (by omega) comp,escapes (by unfold Stride.Rad;omega) (by exact (by decide : Odd 103).pow),
    ordinary (by omega),clean_small (by omega) low wheel_bound,
    fun x hx le => Power.transfer (by omega) low hx (by omega),div⟩


theorem barrier {L : ℕ} (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (length : K < 9*L)
    (wheel : ∀ n : ℕ, n.Coprime 111546435 → D.kill n=false)
    (fallback : Coin.Fallback D T) (B : ℕ) :
    ∃ b, B < b ∧ M ≤ (ones b).size ∧ Odd (ones b) ∧ ¬ (ones b).Prime ∧
      ¬ Power.rejects (ones b) ∧ ¬ Ternary.near (ones b) ∧ D.kill (ones b)=false ∧
      ∀ c : Bool, Focus.live (Brief.keep K) M (Sample.width 0) (ones b) [c] ∧
        T.steps (ones b) [c] < fiveCost K (limbs b K) L ∧
        ∀ j : ℕ, let v := decode (ones b) ((2^K)^limbs b K) (Marked.base [c])
                 ¬ v^(2^j) ≡ 1 [MOD ones b] ∧ ¬ v^(2^j)+1 ≡ 0 [MOD ones b] := by
  obtain ⟨b,high,big,lb,odd,bad,miss,no,cp,low,div⟩ := forced (B+45*L*K) M
  have skip := wheel _ cp
  have sz := size_ones b
  have room := long_segment (b:=b) hk (by omega) (by omega) length
  refine ⟨b,by omega,big,odd,bad,miss,no,skip,fun c => ?_⟩
  have live := both_live lb big low K c
  have lim := fallback _ bad odd big (mt Ternary.counted no) skip 0
    (iff_of_false (by omega) no) (Nat.zero_le _) _ live
  rw [sz] at lim
  refine ⟨live,by omega,fun j => ?_⟩
  have result := persistence div (by omega) K j c
  simp only [size_ones] at result
  exact result

end BitRace.Replay.Composite.ShapeTest.Power
