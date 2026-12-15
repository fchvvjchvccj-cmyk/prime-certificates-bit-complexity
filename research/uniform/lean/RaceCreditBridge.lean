import RaceCreditBundle

/-! 对两种上游统一计费。支持先试混合证书，失败后仍由原判据兜底。 -/
namespace BitRace.OrbitEnd.Credit

variable {n k d q j x : ℕ} {I : List Item} {L : List Packet}

theorem charged (e : State d ≃ Fin (k+1)) (u b : Bits) (coins : Bool)
    (ok : ∀ v ∈ L, 1<v.h) (hl : b.length=n.size) :
    let t := time d L b
    t ≤ 5*total L+(d+1)*n.size+3 ∧
    loop (program e) coins t (loc e .start) u [] [] (input L b) []=
      some (decide (n.size*d≤total L),[]) ∧
    loop (program e) coins (t-1) (loc e .start) u [] [] (input L b) []=none := by
  have ht := (duration d 1 (tape L) b).1
  have hc := bounded d L b
  rw [hl] at hc
  have hs := totalPrice ok
  refine ⟨by omega,?_,?_⟩
  · dsimp only [time]
    rw [execute e u b coins ok,ite_eq_left le_rfl,hl]
  · dsimp only [time]
    rw [show clock d 1 (tape L) b+1+cost L-1=clock d 1 (tape L) b-1+1+cost L by omega,
      execute e u b coins ok,ite_eq_right (by omega : ¬clock d 1 (tape L) b≤clock d 1 (tape L) b-1)]

theorem wired (e : State 1 ≃ Fin (k+1)) (u b : Bits) (coins : Bool)
    (ok : front n q j x I=true) (hl : b.length=n.size) :
    let L := bundle q j I
    let t := time 1 L b
    t ≤ 5*total L+2*n.size+3 ∧
    loop (program e) coins t (loc e .start) u [] [] (input L b) []=some (verify n q j x I,[]) ∧
    loop (program e) coins (t-1) (loc e .start) u [] [] (input L b) []=none := by
  obtain ⟨_,ha,hg,_⟩ := checked ok
  have hc : ∀ v ∈ bundle q j I, 1<v.h := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact ha.1
    exact (hg.2 v h).1.one_lt
  simpa only [verify,ok,Bool.true_and,mul_one] using charged e u b coins hc hl

theorem hybrid {found : Prop} {yes fallback : Bool}
    (h : found ↔ n.Prime) (route : yes=(verify n q j x I || fallback))
    (rest : verify n q j x I=false → (fallback=true ↔ n.Prime)) :
    yes=true ↔ found := by
  rw [route,h]
  cases hv : verify n q j x I with
  | false => simpa using rest hv
  | true => simp [sound hv]

theorem trimmed {a : Packet} (less : total L<n.size*d) (last : a.h≤n)
    (valid : ∀ v ∈ L++[a], 1<v.h) (b : Bits) (hl : b.length=n.size) :
    time d (L++[a]) b ≤ (6*d+11)*n.size+3 := by
  have hs := Nat.size_le_size last
  have hc := bounded d (L++[a]) b
  rw [hl] at hc
  have hp := totalPrice valid
  have hm : total (L++[a])=total L+a.points := by simp [total]
  have hb : a.bonus.toNat≤1 := by cases a.bonus <;> decide
  have hh : a.points≤2*n.size+1 := by
    unfold Packet.points Packet.bits
    split <;> omega
  rw [show (6*d+11)*n.size=6*(n.size*d)+11*n.size by ring]
  rw [Nat.succ_mul,mul_comm d] at hc
  omega

end BitRace.OrbitEnd.Credit
