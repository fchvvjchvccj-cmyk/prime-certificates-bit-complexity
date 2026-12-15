import RaceStreamMachine
import RaceStreamPower
import RaceStrideBridge

/-! 把有限控制终检接到逐输入的验收义务。局部证据必须由上游验证，不能相信外来宽度。 -/
namespace BitRace.OrbitEnd
open PlusTrace Finset

variable {n m r k : ℕ} [NeZero m] {S : Finset ℕ}

theorem fixedCap (valid : ∀ h ∈ S, 1<h)
    (hit : pass m r n (width n S)=true) :
    n < (r+1)*(S.lcm id)^2+3 := by
  have hM : S.lcm id≠0 := Finset.lcm_ne_zero_iff.mpr fun h hh =>
    ne_of_gt (lt_trans Nat.zero_lt_one (valid h hh))
  have hd : width n S ∣ (S.lcm id)^2 := by
    rw [sq]
    apply Finset.lcm_dvd
    intro h hh
    have d : h ∣ S.lcm id := dvd_lcm (f:=id) hh
    exact Nat.mul_dvd_mul d ((Nat.gcd_dvd_left _ _).trans d)
  have hl := Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hM) 2) hd
  rw [pass,Bool.and_eq_true,decide_eq_true_eq] at hit
  exact hit.1.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _)

theorem wired (e : Addr m r ≃ Fin (k+1)) (x a w : Bits) (c : Bool)
    (hl : w.length=a.length) (ha : Duo.read a=n) (hw : Duo.read w=width n S)
    (two : 2≤n) (ok : ∀ h ∈ S, Local n h) :
    ∃ b : Bool, (b=true → n.Prime) ∧ b=pass m r n (width n S) ∧
      loop (code e) c (2*a.length+2) (e (entry (initial m r))) x [] a w []=some (b,[]) ∧
      loop (code e) c (2*a.length+1) (e (entry (initial m r))) x [] a w []=none := by
  have ht := terminalTime e x a w hl c
  rw [ha,hw] at ht
  exact ⟨_,safe two ok,rfl,ht⟩

/-- 用 Shift.exactness 实例化 exactAt，供给义务必须对每一条活跃素数路径成立。 -/
theorem answerAt {found : Prop} {yes pre : Bool} (two : 2≤n)
    (exactAt : found ↔ n.Prime) (verify : pre=true → ∀ h ∈ S, Local n h)
    (backend : yes=(pre && pass m r n (width n S)))
    (cover : n.Prime → pre=true ∧ pass m r n (width n S)=true) :
    yes=true ↔ found := by
  rw [backend,Bool.and_eq_true,exactAt]
  exact ⟨fun h => safe two (verify h.1) h.2,cover⟩

end BitRace.OrbitEnd

namespace BitRace.PlusTrace.Turn.Stream

def verify (D n : ℕ) (z : Bits) :=
  match Order.select n with
  | some c => if z.length=n.size then inspect n c.q c.j (Order.block D n) (Duo.read z) else false
  | none => decide (z.length=Step.width n) && Step.judge n (Duo.read z+1)

theorem agrees (D n : ℕ) (z : Bits) : verify D n z=History.verifyLog D n z := by
  simp only [verify,History.verifyLog,equivalent,History.inspect_eq]
  rfl

theorem sound {D n : ℕ} {z : Bits} (ok : verify D n z=true) :
    n.Prime ∧ 0<z.length ∧ z.length ≤ budget n.size :=
  History.sound ((agrees D n z).symm.trans ok)

theorem complete {n : ℕ} (hp : n.Prime) (D : ℕ) :
    ∃ z y : Bits, z.length=Step.width n ∧ History.produce D n z=some y ∧ verify D n y=true := by
  simp only [agrees]
  exact History.complete hp D

end BitRace.PlusTrace.Turn.Stream
