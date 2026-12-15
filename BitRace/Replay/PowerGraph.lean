import BitRace.Replay.PowerTraffic
import BitRace.Replay.PowerMerge

/-! Every sign-only leaf contains every odd unit square. This
survives arbitrary compositions of independent sign rows and
the checked parity bridges. -/
namespace BitRace.PowerClass.Lower
open Sign Finset
variable {n h k r e x i j : ℕ}

theorem nonnegative (even : 2 ∣ e) (D : ℤ) (_odd : Odd x) :
    0 ≤ jacobiSym D (x^e) := by
  obtain ⟨u,rfl⟩ := even
  rw [jacobiSym.pow_right,mul_comm 2,pow_mul]
  exact sq_nonneg _

theorem rows {A : Rows r} (v : A.Valid n h) (odd : Odd n) (even : 2 ∣ e) :
    Covers n h e := by
  refine ⟨v.large,v.unit,?_⟩
  intro x ox cop
  obtain ⟨⟨T,i⟩,eq⟩ := v.full odd (ZMod.unitOfCoprime (x^e) (cop.pow_left e))
  have same := congrArg (fun z : (ZMod h)ˣ => (z:ZMod h)) eq.symm
  change (↑(x^e):ZMod h) = (Rows.data n A T i.val:ZMod h) at same
  have cmp := (ZMod.natCast_eq_natCast_iff _ _ _).mp same
  have empty : T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    have a := (v.support j).agree (ox.pow : Odd (x^e))
      ((v.odds T).mul (odd.pow : Odd (n^i.val))) cmp
    change jacobiSym (A.d j) (x^e) = jacobiSym (A.d j) (Rows.data n A T i.val) at a
    rw [v.read odd,ite_eq_left hj] at a
    have := nonnegative even (A.d j) ox
    omega
  rw [empty,Rows.data,Rows.word,prod_empty,one_mul] at cmp
  exact ⟨i.val,i.isLt,cmp⟩

theorem agree (odd : Odd n) (even : 2 ∣ e) (ox : Odd x)
    {D E : ℤ} (m : Match n h k D E)
    (l : x^e ≡ n^i [MOD h]) (r : x^e ≡ n^j [MOD k]) :
    i ≡ j [MOD 2] := by
  have a := m.left.agree (ox.pow : Odd (x^e)) (odd.pow : Odd (n^i)) l
  have b := m.right.agree (ox.pow : Odd (x^e)) (odd.pow : Odd (n^j)) r
  rw [jacobiSym.pow_right D n,m.first] at a
  rw [jacobiSym.pow_right E n,m.second] at b
  have u : ¬ Odd i := by
    intro h
    have := nonnegative even D ox
    rw [a,h.neg_one_pow] at this
    omega
  have v : ¬ Odd j := by
    intro h
    have := nonnegative even E ox
    rw [b,h.neg_one_pow] at this
    omega
  rw [Nat.odd_iff] at u v
  unfold Nat.ModEq
  omega

theorem connect (a : Covers n h e) (b : Covers n k e) (odd : Odd n)
    (even : 2 ∣ e) {m : ℕ}
    (step : Nat.gcd (period n h) (period n k) ∣ Nat.lcm (period n (Nat.gcd h k)) m)
    (patch : m=1 ∨ m=2 ∧ ∃ D E, Match n h k D E) : Covers n (Nat.lcm h k) e := by
  apply overlap a b
  intro x ox _ i j l r
  apply Nat.ModEq.of_dvd step
  apply Nat.modEq_and_modEq_iff_modEq_lcm.mp
  constructor
  · have cp := a.2.1.of_dvd_right (Nat.gcd_dvd_left h k)
    exact (periodic (Nat.gcd_pos_of_pos_left k (by have := a.1;omega)) cp).mp
      ((l.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans (r.of_dvd (Nat.gcd_dvd_right _ _)))
  · rcases patch with one|⟨two,D,E,test⟩
    · rw [one];exact Nat.modEq_one
    · rw [two];exact agree odd even ox test l r

def Budget (n e : ℕ) : Graph → Prop
  | .full _ => True
  | .half _ _ _ _ => True
  | .group T _ => Narrow n e T
  | .join l r _ => Budget n e l ∧ Budget n e r

theorem graph {G : Graph} {t : ℕ} (ok : G.Valid n t) (small : Budget n e G)
    (odd : Odd n) (even : 2 ∣ e) : Covers n G.base e := by
  induction G with
  | full h =>
    obtain ⟨hi,cp,eq⟩ := ok
    apply basic hi cp
    rw [index,eq,Nat.div_self (Nat.totient_pos.mpr (by omega))]
    exact one_dvd _
  | half h u D w =>
    have v := ok.1
    apply basic v.hi v.unit
    rw [index,v.count,Nat.mul_div_cancel _ (live (by have := v.hi;omega) v.unit)]
    exact even
  | group T a => exact shape (Scalar.Triangular.sub ok) small
  | join l r tag ih jh =>
    refine connect (ih ok.1 small.1) (jh ok.2.1 small.2) odd even ok.2.2.2 ?_
    cases tag with
    | none => exact Or.inl rfl
    | some entry => exact Or.inr ⟨rfl,_,_,ok.2.2.1.1⟩

def Limited {m : ℕ} (n e : ℕ) : Network m → Prop
  | .old g => Budget n e g
  | .basis _ _ _ _ => True
  | .glue l r _ => Limited n e l ∧ Limited n e r

theorem network {m t : ℕ} {G : Network m} {S : Stock m} (ok : G.Valid n t S)
    (small : Limited n e G) (odd : Odd n) (even : 2 ∣ e) : Covers n G.base e := by
  induction G with
  | old g => exact graph ok small odd even
  | basis h r A plans => exact rows ok.1 odd even
  | glue l r tag ih jh =>
    refine connect (ih ok.1 small.1) (jh ok.2.1 small.2) odd even ok.2.2.1 ?_
    cases tag with
    | none => exact Or.inl rfl
    | some entry => exact Or.inr ⟨rfl,_,_,(ok.2.2.2 entry rfl).1⟩

end BitRace.PowerClass.Lower


/-! The obstruction is conditional on directly visiting all
members of the orbit. It does not exclude implicit or batched tests. -/
namespace BitRace.PowerClass.Lower
open Sign
variable {n h e t : ℕ}

theorem sign_period {N D E : ℤ} {B : ℕ} (pos : 0 < h) (cop : n.Coprime h)
    (fm : Centred.Form n N h D E B) : period n h ≤ 2 := by
  have square : (h:ℤ) ∣ (n:ℤ)^2-1 := by
    have norm : (n:ℤ)^2 = N^2 := by rw [← fm.sign,sq_abs]
    rw [norm,show N^2-1=(N-1)*(N+1) by ring]
    apply dvd_mul_of_dvd_left
    exact ⟨D+h*E,by rw [fm.expand];ring⟩
  have same : n^2 ≡ 1 [MOD h] := by
    have eq := (Int.modEq_iff_dvd.mpr square).symm
    rw [← Int.natCast_modEq_iff,Nat.cast_pow,Nat.cast_one]
    exact eq
  exact Nat.le_of_dvd (by decide) ((returns pos cop).mpr same)

theorem enumeration (ok : Covers n h e) (pos : 0 < e) (job : End n h)
    (hb : 131072 ≤ n.size) (small : 20*n.size.size*e ≤ n.size) :
    n < h^2 ∧ Clean n h ∧ 2*n.size^2 < period n h := by
  have price := expensive ok pos (end_large ok.1 job) hb small
  rcases job with ⟨wide,clean⟩|⟨N,D,E,B,fm,_⟩
  · exact ⟨wide,clean,price⟩
  have stop := sign_period (by have := ok.1;omega) ok.2.1 fm
  nlinarith

theorem barrier {m : ℕ} {S : Stock m} {G : Network m} (odd : Odd n)
    (ok : G.Valid n t S) (lim : Limited n e G) (pos : 0 < e) (even : 2 ∣ e)
    (job : End n G.base) (hb : 131072 ≤ n.size) (small : 20*n.size.size*e ≤ n.size) :
    n < G.base^2 ∧ Clean n G.base ∧
    CM.U n.size+2*n.size < period n G.base ∧ CM.V n.size+2*n.size < period n G.base := by
  have c := network ok lim odd even
  obtain ⟨hi,pass,big⟩ := enumeration c pos job hb small
  have upper := CM.U_le_square (show 65 ≤ n.size by omega)
  have second := CM.V_le_U n.size
  exact ⟨hi,pass,by nlinarith,by nlinarith⟩

theorem signs {m : ℕ} {S : Stock m} {G : Network m} (odd : Odd n)
    (ok : G.Valid n t S) (lim : Limited n 2 G)
    (job : End n G.base) (hb : 131072 ≤ n.size) :
    2*n.size^2 < period n G.base := by
  have size := Focus.Sample.logarithm hb
  have cap : 20*n.size.size*2 ≤ n.size := by
    have sq : 2 ≤ n.size.size^2 := by nlinarith [size.1]
    have product := Nat.mul_le_mul_left n.size.size sq
    exact (show 20*n.size.size*2 ≤ 20*n.size.size^3 by nlinarith).trans size.2
  exact (enumeration (network ok lim odd (dvd_refl _)) (by decide) job hb cap).2.2

end BitRace.PowerClass.Lower
