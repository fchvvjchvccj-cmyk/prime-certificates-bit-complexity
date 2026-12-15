import RaceBatchBill

/-! 树叶比旧筛的候选少，但每叶至少有一个独占执行位置时仍无法达标。 -/
namespace BitRace.PlusTrace.Batch

theorem grows (e : ℕ) (h : 32 ≤ e) : (8*e)^2 < (2:ℕ)^e := by
  induction e,h using Nat.le_induction with
  | base => decide
  | succ e he ih =>
    rw [pow_succ (2:ℕ) e]
    have ht : (8*(e+1))^2 < 2*(8*e)^2 := by nlinarith
    omega

theorem wide (b : ℕ) (h : 132 ≤ b) : b^2 < width b :=
  lt_of_le_of_lt (Nat.pow_le_pow_left (by unfold height;omega : b ≤ 8*height b) 2)
    (grows _ (by unfold height;omega))

def Late (n : ℕ) :=
  n%72=43 ∧ 132 ≤ n.size ∧ test n = check n 6 (height n.size) ∧
  ∀ t : ℕ, (Fin (width n.size) ↪ Fin t) → CM.V n.size < t ∧ CM.U n.size < t

theorem slow {n : ℕ} (hn : n%72=43) (hb : 132 ≤ n.size) : Late n := by
  refine ⟨hn,hb,?_,?_⟩
  · simp [test,show ¬n<12 by omega,show n%2≠0 by omega,show n%3≠0 by omega]
  intro t paid
  have ht := Fintype.card_le_of_embedding paid
  simp only [Fintype.card_fin] at ht
  have h := (wide _ hb).trans_le ht
  have hu : CM.U n.size < t := by nlinarith [CM.U_upper n.size]
  exact ⟨(CM.V_le_U _).trans_lt hu,hu⟩

theorem both (L m : ℕ) (hm : Nat.Coprime 72 m) :
    (∃ p > L, p.Prime ∧ (p-1).Coprime m ∧ (p+1).Coprime m ∧ Late p) ∧
    (∃ p > L, ∃ q > p, p.Prime ∧ q.Prime ∧ ¬(p*q).Prime ∧
      (p*q-1).Coprime m ∧ (p*q+1).Coprime m ∧ Late (p*q)) := by
  constructor
  · obtain ⟨p,hp,pr,h,h₁,h₂⟩ := Cross.avoid (L+2^132) m hm
    have hb : 132 < p.size := Nat.lt_size.mpr (by omega)
    exact ⟨p,by omega,pr,h₁,h₂,slow h hb.le⟩
  obtain ⟨p,hp,q,hq,pr,qr,n,_,he,h,h₁,h₂,_⟩ := Cross.lateComposite (L+2^132) m hm
  subst n
  have hb : 132 < (p*q).size := Nat.lt_size.mpr (by have := Nat.le_mul_of_pos_right p qr.pos;omega)
  exact ⟨p,by omega,q,hq,pr,qr,composite pr.one_lt qr.one_lt rfl,h₁,h₂,slow h hb.le⟩

end BitRace.PlusTrace.Batch
