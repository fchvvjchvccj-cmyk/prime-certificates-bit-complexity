import MultiScreen

/-! 任意多行成功后只合并为一个主项。两个样例的周期一和较长周期分别给出缺口。 -/
namespace BitRace.OrbitEnd.Multi.Gap
open Credit Replay.Composite ShapeTest.Power

variable {F n d p : ℕ} {L : List Packet}

theorem small (two : 2≤n) (base : Anchor n F) (bad : ¬n.Prime) :
    (seed F).points < n.size := by
  obtain ⟨big,dv,r,hr,rd,h⟩ := base
  obtain ⟨w,e⟩ := rd
  have hw : 1<w := by
    by_contra! le
    rcases (show w=0 ∨ w=1 by omega) with rfl|rfl
    · simp at e;omega
    · rw [mul_one] at e;exact bad (e.symm ▸ hr)
  have wf : F ∣ w-1 := by
    have m : r ≡ 1 [MOD F] := ((Nat.modEq_iff_dvd' hr.one_lt.le).mpr h).symm
    have he : n ≡ w [MOD F] := by simpa [←e] using m.mul_right w
    exact (Nat.modEq_iff_dvd' hw.le).mp (((Nat.modEq_iff_dvd' (by omega : 1≤n)).mpr dv).trans he)
  have low : 2^(seed F).points ≤ F^2 := Packet.lower (a:=seed F) (show 0<F by omega)
  have a := Nat.le_of_dvd (by have := hr.one_lt;omega : 0<r-1) h
  have b := Nat.le_of_dvd (by omega : 0<w-1) wf
  have lt : F^2<n := by rw [sq,e];exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  exact Nat.lt_size.mpr (low.trans lt.le)

theorem later (h : 6*p.size ≤ n.size) (two : 2≤n) (base : Anchor n F) (bad : ¬n.Prime)
    (hp : p.Prime) (dv : p ∣ n) (hd : 1<d) (ok : Good n d L) :
    total (seed F::L) + (n.size-6*p.size)*(d-1)+2 ≤ n.size*d := by
  have a := small two base bad
  have l := scoreLimit two (by omega) hp dv ok
  change (seed F).points + total L + _ + 2 ≤ _
  have u := congrArg (fun z => z*(d-1)) (Nat.sub_add_cancel h)
  have v := congrArg (fun z => n.size*z) (Nat.sub_add_cancel hd.le)
  have t := Nat.mul_le_mul_left (3*p.size) (show d ≤ 2*(d-1) by omega)
  nlinarith only [a,l,u,v,t]


theorem jet (base : Anchor High.Jet.N F) (ok : Good High.Jet.N 1 L)
    (cp : ∀ a ∈ L, F.Coprime a.h) : total (seed F::L)+9 ≤ 149197 :=
  margin (by decide : 3≤JetGate.exponent) (by decide) base ok cp Multi.jet JetGate.counter.2.1

theorem duo (base : Anchor High.Table.N F) (ok : Good High.Table.N 1 L)
    (cp : ∀ a ∈ L, F.Coprime a.h) : total (seed F::L)+9 ≤ 150827 :=
  margin (by decide : 3≤DuoGate.exponent) (by decide) base ok cp Multi.duo DuoGate.counter.2.1

end BitRace.OrbitEnd.Multi.Gap
