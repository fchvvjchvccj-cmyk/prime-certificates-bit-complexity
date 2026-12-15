import BitRace.Replay.SixPacket

/-! 在实际复位帧上保留每个成功和失败字。可达字长度由原前端规定，
    不额外读取因子、分支标志或随机位。 -/

namespace BitRace.ShortOrder.Prefix.Reuse.Sixth

open Dispatch EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep
open Marked.MontGuard

variable {n a h K M : ℕ} {z : Bits} {auth : ℕ → Bool} {l : List ℕ}

theorem range (hm : 2048 ≤ M) (live : reached K M n z) :
    0 < current K n z ∧ current K n z < n := by
  obtain ⟨hb,ho,hz,_⟩ := live
  have : NeZero n := ⟨ho.pos.ne'⟩
  have cp : ((2^K)^limbs n.size K).Coprime n :=
    ((Nat.coprime_two_left.mpr ho).pow_left _).pow_left _
  have ha : Marked.base z ≡ current K n z*((2^K)^limbs n.size K) [MOD n] :=
    represented ho.pos cp
  have ht := Frame.raw_base (hm.trans hb) hz
  refine ⟨?_,ZMod.val_lt _⟩
  by_contra! he
  rw [Nat.ModEq,Nat.mod_eq_of_lt ht.2,show current K n z = 0 by omega,zero_mul,Nat.zero_mod] at ha
  exact ht.1.ne' ha

theorem on_frame (hm : 2048 ≤ M) (live : reached K M n z) (hd : 6 ∣ n-1)
    (check : auth 3 = true) (safe : ∀ q, auth q = true → Nat.Prime q) :
    (run auth n (current K n z) l ((n-1)/6)).yes =
      (test auth n (current K n z) (2::3::l)).yes :=
  equivalent (by have := live.1;omega) (Nat.mul_div_cancel' hd).symm
    (range hm live).1 (range hm live).2 check safe

theorem miss_of_fermat (hn : 1 < n) (eq : n-1 = 6*h) (fail : a^(n-1)%n ≠ 1) :
    slot ((a : ZMod n)^h) = 0 := by
  by_contra ne
  apply fail
  apply mod_one hn
  rw [eq,mul_comm 6 h,pow_mul]
  rcases cases_of_match ne with ⟨_,hw⟩|⟨_,hw⟩|⟨_,hs⟩|⟨_,hs⟩
  · rw [hw,one_pow]
  · rw [hw];norm_num
  · rw [show 6 = 3*2 from rfl,pow_mul,(plus eq hn hs).1,one_pow]
  · rw [show 6 = 3*2 from rfl,pow_mul,(minus eq hn hs).1];norm_num

theorem rejected (hn : 1 < n) (eq : n-1 = 6*h) (fail : a^(n-1)%n ≠ 1) :
    run auth n a l h = ⟨false,[h],[],none⟩ := by
  rw [after,ite_eq_left (miss_of_fermat hn eq fail)]
  rfl

theorem bad_frame (hm : 2048 ≤ M) (live : reached K M n z) (hd : 6 ∣ n-1)
    (fail : (current K n z)^(n-1)%n ≠ 1) :
    run auth n (current K n z) l ((n-1)/6) = ⟨false,[(n-1)/6],[],none⟩ :=
  rejected (by have := range hm live;omega) (Nat.mul_div_cancel' hd).symm fail

variable {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (J : Job e d M S)

/-- 这是一个后继正确性与覆盖性的接口，机器表仍须由实现给出。 -/
def Implements (auth : ℕ → Bool) : Prop :=
  ∀ n z, reached K M n z → ∃ l,
    (n.Prime → ∃ u, Split n u l ∧ u ≤ 2^(n.size/4) ∧ ∀ q ∈ l, q=2 ∨ auth q = true) ∧
    J.yes n z = (select auth n (current K n z) l).yes

theorem partial_iff (safe : ∀ q, auth q = true → Nat.Prime q) :
    Implements J auth ↔ Partial J auth := by
  simp only [Implements,Partial,current,select_eq safe]

theorem block {e : Lane 16384 ≃ Column (MulDigit.width 16384)}
    {d : Mont.Ext 16384} [Fintype S] (J : Job e d M S)
    (hm : 131072 ≤ M) (ok : ∀ q, auth q = true → Nat.Prime q)
    (impl : Implements J auth)
    (time : ∀ n z, reached 16384 M n z → 23 * J.steps n z ≤ 15*n.size^2) :
    D3.Frozen :=
  partial_block J hm ok ((partial_iff J ok).mp impl) time

end BitRace.ShortOrder.Prefix.Reuse.Sixth
