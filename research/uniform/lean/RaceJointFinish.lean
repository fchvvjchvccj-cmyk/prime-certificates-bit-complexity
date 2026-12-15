import RaceJointCertificate
import RaceCreditBridge

/-! 复用十六地址的终检。初态已含通过算术核验的内部记录和等长输入。
    返回假表示证书不足，若需继续试验，应把停机指令另接后继。 -/
namespace BitRace.OrbitEnd.Joint
open Credit

def ticks (w : Cert) (n : ℕ) := time 1 w.book n.bits

theorem terminal {w : Cert} {n k : ℕ} (e : State 1 ≃ Fin (k+1)) (x : Bits) (coins : Bool)
    (ok : w.check n=true) :
    let t := ticks w n
    t ≤ 5*total w.book+2*n.size+3 ∧
    (w.run n=true → n.Prime) ∧
    loop (program e) coins t (loc e .start) x [] [] (input w.book n.bits) []=some (w.run n,[]) ∧
    loop (program e) coins (t-1) (loc e .start) x [] [] (input w.book n.bits) []=none := by
  obtain ⟨_,_,base,big,_,_,r,_⟩ := Cert.checked ok
  have h : ∀ v ∈ w.book, 1<v.h := by
    intro v hv
    unfold Cert.book ledger at hv
    split at hv <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hv <;>
      rcases hv with rfl|rfl|rfl
    · exact base.1
    · exact big
    · decide
    · exact base.1
    · exact big
    · exact r
  have g := charged e x n.bits coins h (n:=n) (by rw [Nat.size_eq_bits_len])
  refine ⟨g.1,Cert.sound,?_,g.2.2⟩
  simpa only [ticks,Cert.run,ok,Bool.true_and,mul_one] using g.2.1

end BitRace.OrbitEnd.Joint
