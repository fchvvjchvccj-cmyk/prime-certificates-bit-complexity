import tools.e3.BlockJob

/-! 固定块长可以快速截住整族。任意有限块长表仍有新的强伪素数逃过。 -/
namespace BitRace.Replay.Composite.Early

open DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}

theorem separate (hk : 2 ≤ k) (lt : k < h) (large : 2^h ≤ n)
    (a : shape h n) : ¬ shape k n := by
  obtain ⟨u,hu⟩ := a
  rintro ⟨t,ht⟩
  have kp := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : k ≠ 0)
  have hp := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) lt
  have pn : 0 < n := by omega
  have small := Nat.le_mul_of_pos_left n (by omega : 0 < 2^k-1)
  have order : t < u := by
    by_contra! le
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) le
    have := Nat.mul_lt_mul_of_pos_right (by omega : 2^k-1 < 2^h-1) pn
    omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le order.le
  rw [pow_add,← ht] at hu
  have hi : 2^v < n := by
    by_contra! le
    have lo := Nat.mul_le_mul small le
    have up := Nat.mul_le_mul_right n (by omega : 2^h-1 ≤ n-1)
    nth_rw 2 [Nat.sub_mul] at up
    rw [one_mul] at up
    rw [add_mul,one_mul] at hu
    omega
  have eq : 1 ≡ 2^v [MOD n] := by
    have step (d : ℕ) : d*n+1 ≡ 1 [MOD n] := by
      change (d*n+1)%n = 1%n
      simp [Nat.add_mod]
    have e := (step (2^k-1)).mul_right (2^v)
    rw [← hu,one_mul] at e
    exact (step _).symm.trans e
  exact (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : v ≠ 0)).ne
    (eq.eq_of_lt_of_lt (by omega) hi)

theorem escapes (B M b : ℕ) (f : Octant.Target 16384) (hx : 0 < x) :
    ∃ h n r z, B < h ∧ b < n.size ∧ Liar h r n ∧ x.Coprime n ∧
      Dispatch.reached 16384 M n z ∧ Octant.pick f n z = true ∧ (value n z).Coprime n ∧
      ∀ k, 2 ≤ k → k ≤ B → gate k n = false := by
  let h := 2*B+3
  have big : B < h := by unfold h;omega
  have odd : Odd h := ⟨B+1,by unfold h;omega⟩
  obtain ⟨n,r,z,sz,a,cp,live,pick,_,unit⟩ :=
    selected (by unfold h;omega : 2 ≤ h) odd hx M (b+h) f
  refine ⟨h,n,r,z,big,by omega,a,cp,live,pick,unit,fun k hk le => ?_⟩
  exact Bool.eq_false_iff.mpr (fun hit =>
    separate hk (le.trans_lt big) (Nat.lt_size.mp (by omega)) a.hit (gate_iff.mp hit))

variable {A : Type} {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)}
    {d : Mont.Ext 16384} (J : Dispatch.Job e d M A)

theorem killer (hh : 2 ≤ h) (oh : Odd h) (hm : 131072 ≤ M) (limit : h*h < M)
    (hx : 0 < x) (b : ℕ) (f : Octant.Target 16384) :
    (∀ p z, Nat.Prime p → M ≤ Nat.size p → (screen J h hh hm).yes p z = J.yes p z) ∧
    ∃ n r z, b < n.size ∧ Liar h r n ∧ x.Coprime n ∧ Dispatch.reached 16384 M n z ∧
      Octant.pick f n z = true ∧ (value n z).Coprime n ∧
      (∀ w, (screen J h hh hm).yes n w = false ∧ (screen J h hh hm).steps n w ≤ 26*n.size) ∧
      ((screen J h hh hm).core le_rfl hm).Deadline n 0 := by
  obtain ⟨n,r,z,sz,a,cp,live,pick,_,unit⟩ := selected hh oh hx M b f
  exact ⟨fun _ _ hp hb => (prime J hh hm limit hp hb).1,n,r,z,sz,a,cp,live,pick,unit,
    fun w => ⟨(caught J (z:=w) hh hm a.hit live.1).1,(caught J (z:=w) hh hm a.hit live.1).2.2.1⟩,
    (caught J (z:=z) hh hm a.hit live.1).2.2.2⟩

end BitRace.Replay.Composite.Early
