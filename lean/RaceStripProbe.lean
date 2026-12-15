import RaceBatchProfile

/-! 由加权和或加权差复原两个因子。终行允许第一个系数为零，
    始终用正的第二个系数还原真因子。 -/
namespace BitRace.PlusTrace.EuclidStrip
open Band
variable {n A B r q U V M : ℕ}

def gap (x y : ℕ) := x-y+(y-x)

def unpack (n q s d : ℕ) :=
  proper n ((s+d)/2/q) || proper n ((s-d)/2/q)

def moduli : List ℕ := [64,63,65,11,17,19]

def possible (x : ℕ) : Bool :=
  moduli.all fun m => (List.range m).any fun i => i^2%m == x%m

theorem possible_sq (x : ℕ) : possible (x^2) = true := by
  apply List.all_eq_true.mpr
  intro m hm
  have hp : 0 < m := by simp [moduli] at hm;omega
  apply List.any_eq_true.mpr
  exact ⟨x%m,List.mem_range.mpr (Nat.mod_lt _ hp),by rw [beq_iff_eq];exact (Nat.pow_mod x 2 m).symm⟩

def eligible (c z : ℕ) (p : Bool) :=
  if p then decide (c ≤ z^2) && possible (z^2-c)
  else possible (z^2+c)

def probe (n M r q : ℕ) (p : Bool) (z : ℕ) :=
  let v := if p then z else gap z M
  if r=0 then proper n (v/q) else
  let c := 4*r*q*n
  if eligible c v p then
    let w := if p then v^2-c else v^2+c
    let t := Nat.sqrt w
    t*t == w && (if p then unpack n q v t else unpack n q t v)
  else false

def target (p : Bool) (M U V : ℕ) :=
  if p then U+V else U+M-V

theorem gap_sq (U V : ℕ) : gap U V ^ 2+4*(U*V)=(U+V)^2 := by
  rcases le_total U V with h|h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show gap U (U+t)=t by unfold gap;omega];ring
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show gap (V+t) V=t by unfold gap;omega];ring

theorem decode (hq : 0<q) (ha : 1<A) (hb : 1<B) (hn : n=A*B)
    (hv : V=q*B) (U : ℕ) :
    unpack n q (U+V) (gap U V) = true := by
  have ht : proper n (V/q) = true := by
    rw [hv,Nat.mul_div_cancel_left _ hq,proper,decide_eq_true_eq]
    exact ⟨hb,hn.symm ▸ lt_mul_of_one_lt_left (by omega) ha,hn.symm ▸ dvd_mul_left _ _⟩
  rw [unpack,Bool.or_eq_true]
  rcases le_total U V with h|h
  · left; rwa [show (U+V+gap U V)/2=V by unfold gap;omega]
  · right; rwa [show (U+V-gap U V)/2=V by unfold gap;omega]

theorem found (hq : 0<q) (ha : 1<A) (hb : 1<B) (hn : n=A*B)
    (hu : U=r*A) (hv : V=q*B) (h : V<M) (p : Bool) :
    probe n M r q p (target p M U V)=true := by
  have he : 4*r*q*n=4*(U*V) := by rw [hu,hv,hn];ring
  have hs := gap_sq U V
  by_cases hr : r=0
  · have hu₀ : U=0 := by rw [hu,hr,zero_mul]
    have ht : proper n (V/q) = true := by
      rw [hv,Nat.mul_div_cancel_left _ hq,proper,decide_eq_true_eq]
      exact ⟨hb,hn.symm ▸ lt_mul_of_one_lt_left (by omega) ha,hn.symm ▸ dvd_mul_left _ _⟩
    cases p <;> simp [probe,target,hu₀,hr,show gap (M-V) M=V by unfold gap;omega,ht]
  cases p
  · simp only [probe,target,Bool.false_eq_true,ite_false,he,hr,eligible]
    rw [show gap (U+M-V) M=gap U V by unfold gap;omega,hs,possible_sq,Nat.sqrt_eq']
    simp [← sq,decode hq ha hb hn hv]
  · have hx : 4*(U*V) ≤ (U+V)^2 := by omega
    simp only [probe,target,ite_true,he,hr,ite_false,eligible,decide_eq_true hx,Bool.true_and]
    rw [Nat.sub_eq_of_eq_add hs.symm,possible_sq,Nat.sqrt_eq']
    simp [← sq,decode hq ha hb hn hv]

theorem clearProbe (hp : n.Prime) (p : Bool) (z : ℕ) : probe n M r q p z=false := by
  have hf (d : ℕ) : proper n d = false := by
    simp only [proper,decide_eq_false_iff_not]
    rintro ⟨hl,hr,hd⟩
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  cases p <;> simp [probe,unpack,hf]

end BitRace.PlusTrace.EuclidStrip
