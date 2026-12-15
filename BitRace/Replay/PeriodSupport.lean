import BitRace.Replay.PeriodGate

/-! The full set of pair tests always covers the overlap. A plan
can discard any of them as long as the gcd divisibility remains. -/
namespace BitRace.PowerClass
open Finset Polynomial
variable {n d r a b : ℕ} {S : Finset ℕ}

theorem distribute (pa : 0 < a) (pb : 0 < b) (pd : 0 < d) :
    Nat.gcd (Nat.lcm a b) d = Nat.lcm (Nat.gcd a d) (Nat.gcd b d) := by
  have ac := Nat.gcd_pos_of_pos_left d pa
  have bc := Nat.gcd_pos_of_pos_left d pb
  have e := Nat.lcm_pos pa pb
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left d e).ne'
    (Nat.lcm_pos ac bc).ne'
  rw [Nat.factorization_gcd e.ne' pd.ne',Nat.factorization_lcm pa.ne' pb.ne',
    Nat.factorization_lcm ac.ne' bc.ne',Nat.factorization_gcd pa.ne' pd.ne',
    Nat.factorization_gcd pb.ne' pd.ne']
  intro i
  simp only [Finsupp.sup_apply,Finsupp.inf_apply]
  exact inf_sup_right _ _ _

theorem cover (pd : 0 < d)
    (each : ∀ h ∈ S, 1 < h ∧ n.Coprime h ∧ Nat.gcd (period n h) d ∣ r) :
    0 < S.lcm id ∧ n.Coprime (S.lcm id) ∧ Nat.gcd (period n (S.lcm id)) d ∣ r := by
  induction S using Finset.induction_on with
  | empty =>
    have e : period n 1 ∣ 1 := (returns (by decide : 0 < 1) (Nat.coprime_one_right n)).mpr
      (Nat.modEq_one)
    rw [lcm_empty]
    exact ⟨by decide,Nat.coprime_one_right _,(Nat.gcd_dvd_left _ _).trans
      (e.trans (one_dvd _))⟩
  | @insert h s fresh ih =>
    obtain ⟨pos,cop,dv⟩ := each h (mem_insert_self _ _)
    obtain ⟨p,c,k⟩ := ih fun i hi => each i (mem_insert_of_mem hi)
    rw [lcm_insert, id_eq, lcm_eq_nat_lcm]
    have u : 0 < h := by omega
    refine ⟨Nat.lcm_pos u p,(cop.mul_right c).of_dvd_right
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)),?_⟩
    rw [merge_period u p cop c,distribute (live u cop) (live p c) pd]
    exact Nat.lcm_dvd dv k

def limit (T : ℕ) : Plan n → Prop
  | .leaf h _ => h ≤ T
  | .join l r _ L => limit T l ∧ limit T r ∧
    ∀ i, Nat.lcm (L i).u (L i).v ≤ T

def count : Plan n → ℕ
  | .leaf _ _ => 1
  | .join l r m _ => count l + count r + m

theorem attach (hp : n.Prime) {h T : ℕ} (ok : 1 < h) (cop : n.Coprime h)
    (small : h ≤ T) (raw : ∀ j ∈ S, 1 < j ∧ n.Coprime j ∧ j ≤ T) :
    ∃ L : Fin S.card → TestPair n, Fits (S.lcm id) h L ∧
      ∀ i, Nat.lcm (L i).u (L i).v ≤ T^2 := by
  let label : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let k (i : Fin S.card) := (label i).val
  have mem (i) : k i ∈ S := (label i).property
  have good (i) := raw (k i) (mem i)
  have data (i) : 1 < Nat.lcm (k i) h ∧ n.Coprime (Nat.lcm (k i) h) ∧
      Nat.lcm (k i) h ≤ T^2 := by
    obtain ⟨p,c,s⟩ := good i
    have lt : 0 < k i := by omega
    have dv : Nat.lcm (k i) h ∣ k i*h := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    have l := Nat.lcm_pos lt (show 0<h by omega)
    exact ⟨p.trans_le (Nat.le_of_dvd l (Nat.dvd_lcm_left _ _)),(c.mul_right cop).of_dvd_right dv,
      (Nat.le_of_dvd (by positivity) dv).trans (by rw [pow_two];exact Nat.mul_le_mul s small)⟩
  choose P cert using fun i => available hp (data i).1 (data i).2.1
  let L (i) : TestPair n := ⟨k i,h,some (P i)⟩
  refine ⟨L,⟨?_,?_⟩,fun i => (data i).2.2⟩
  · refine (cover (S := S) (n := n) (r := shared (S.lcm id) h L) (live (by omega : 0 < h) cop) ?_).2.2
    intro j hj
    obtain ⟨i,eq⟩ := label.surjective ⟨j,hj⟩
    have e : k i = j := congrArg Subtype.val eq
    refine ⟨(raw j hj).1,(raw j hj).2.1,?_⟩
    rw [← e]
    exact (Finset.dvd_lcm (s := univ) (f := fun i => part (L i)) (mem_univ i)).trans
      (Nat.dvd_lcm_right _ _)
  · intro i
    have a := (good i).1
    exact ⟨by change 0 < k i;omega,Finset.dvd_lcm (f := id) (mem i),
      by change 0 < h;omega,dvd_refl h,cert i⟩

end BitRace.PowerClass


/-! All leaves and pair alignments can be bounded independently
of the potentially enormous combined modulus. -/
namespace BitRace.PowerClass
open Finset
variable {n T : ℕ} {S : Finset ℕ}

theorem family (hp : n.Prime) (ne : S.Nonempty)
    (raw : ∀ h ∈ S, 1 < h ∧ n.Coprime h ∧ h ≤ T) :
    ∃ R : Plan n, R.Valid ∧ R.base = S.lcm id ∧ limit (T^2) R ∧ count R ≤ S.card^2 := by
  induction S using Finset.induction_on with
  | empty => simp at ne
  | @insert h s fresh ih =>
    obtain ⟨pos,cop,size⟩ := raw _ (mem_insert_self _ _)
    obtain ⟨P,ok⟩ := available hp pos cop
    have large := size.trans (Nat.le_self_pow (by decide : 2 ≠ 0) T)
    rcases eq_empty_or_nonempty s with e|yes
    · subst s
      refine ⟨.leaf h (some P),ok,?_,large,?_⟩
      · simp [Plan.base]
      · simp [count]
    have small (j) (hj : j ∈ s) := raw _ (mem_insert_of_mem hj)
    obtain ⟨R,checked,data,cost,tests⟩ := ih yes small
    obtain ⟨L,sign,ms⟩ := attach hp pos cop size small
    refine ⟨.join R (.leaf h (some P)) s.card L,?_,?_,⟨cost,large,ms⟩,?_⟩
    · refine ⟨checked,ok,?_⟩
      change Fits R.base h L
      rwa [data]
    · rw [Plan.base,Plan.base,lcm_insert,data,id_eq,lcm_eq_nat_lcm,Nat.lcm_comm]
    · rw [count,count,card_insert_of_notMem fresh]
      nlinarith

def height (n : ℕ) := max 32 (n.size.size+4)
def threshold (n : ℕ) := 2^height n

theorem low (hb : 65 ≤ n.size) : height n < n.size := by
  have step (j : ℕ) (r : 65 ≤ j) : j < 2^(j-5) := by
    induction j,r using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [show j+1-5 = j-5+1 by omega,pow_succ]
      omega
  have sz := Nat.size_le.mpr (step n.size hb)
  unfold height
  omega

theorem linear (hb : 65 ≤ n.size) :
    threshold n ≤ max (2^32) (32*n.size) := by
  have sz : 0 < n.size.size := Nat.lt_size.mpr (by omega)
  have up := Nat.lt_size.mp (show n.size.size-1 < n.size.size by omega)
  unfold threshold height
  rcases le_total (n.size.size+4) 32 with h|h
  · rw [max_eq_left h];exact le_max_left _ _
  · rw [max_eq_right h,pow_add,show 2^n.size.size = 2^(n.size.size-1)*2 by
        rw [← pow_succ,Nat.sub_add_cancel sz]]
    exact le_trans (show 2^(n.size.size-1)*2*2^4 ≤ 32*n.size by omega) (le_max_right _ _)

open EF.Criterion

theorem supply (hp : n.Prime) (hb : 65 ≤ n.size) :
    ∃ R : Plan n, Checked n R ∧ limit (threshold n ^ 2) R ∧ count R ≤ threshold n ^ 2 := by
  let S := primesAt (height n)
  have bound : 16*n.size < 2^height n := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n.size.size+4 ≤ height n from le_max_right _ _))
    rw [pow_add,mul_comm]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by decide)
  have many : 2^height n < 6*height n*S.card := primesAt_many (le_max_left _ _)
  have ne : S.Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,card_empty,mul_zero] at many
    omega
  have raw (h) (m : h ∈ S) : 1 < h ∧ n.Coprime h ∧ h ≤ threshold n := by
    obtain ⟨pr,eq⟩ := mem_primesAt.mp m
    have small := Nat.size_le.mp eq.le
    have le := Nat.lt_size.mp (low hb)
    exact ⟨pr.one_lt,hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pr.pos
      (small.trans_le le)),small.le⟩
  obtain ⟨R,ok,data,cost,tests⟩ := family hp ne raw
  have count : S.card ≤ threshold n :=
    (card_le_card (filter_subset _ (range (2^height n)))).trans_eq (card_range _)
  have big : n < R.base := by
    by_contra! small
    have b := (Plan.sound ok).1
    have less := Nat.size_le.mpr (small.trans_lt (Nat.lt_size_self n))
    obtain ⟨p,pr,eq,no⟩ := DigitClass.Lifting.Poly3.avoid (show 0 < R.base by omega)
      (show 32 ≤ height n from le_max_left _ _) (by omega)
    exact no (data.symm ▸ (Finset.dvd_lcm (s := S) (f := id) (mem_primesAt.mpr ⟨pr,eq⟩)))
  exact ⟨R,⟨hp.two_le,ok,big.trans_le (Nat.le_self_pow (by decide) _),clear hp _⟩,
    cost,tests.trans (Nat.pow_le_pow_left count _)⟩

end BitRace.PowerClass
