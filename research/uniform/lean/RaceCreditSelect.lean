import RaceCreditSum

/-! 局部模幂仅在模 h 下进行。按严格升序接收已核验素模数，避免重复计数。 -/
namespace BitRace.OrbitEnd.Credit

def residue (n d h : ℕ) := (n:ZMod h)^d

def tag (n d h : ℕ) : Packet := ⟨h,decide (residue n d h=1)⟩
def usable (n d h : ℕ) := decide (residue n d h ^ 2=1)
def select (n d : ℕ) (L : List ℕ) := (L.filter (usable n d)).map (tag n d)

variable {n d h : ℕ} {L : List ℕ}

theorem heavy : (tag n d h).twice=true ↔ n^d ≡ 1 [MOD h] := by
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
  exact decide_eq_true_iff

theorem fits : usable n d h=true ↔ n^(2*d) ≡ 1 [MOD h] := by
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,mul_comm 2 d,pow_mul]
  exact decide_eq_true_iff

theorem selected (ord : L.Pairwise (· < ·))
    (test : ∀ h ∈ L, usable n d h=true → h.Prime ∧ Restriction n h) :
    Good n d (select n d L) := by
  constructor
  · rw [Ordered,select,List.pairwise_map]
    exact ord.filter _
  intro a ha
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hl,hu⟩ := List.mem_filter.mp hh
  obtain ⟨hp,cert⟩ := test _ hl hu
  exact ⟨hp,⟨cert,fits.mp hu⟩,heavy.mp⟩

def gate (n d : ℕ) (L : List ℕ) :=
  decide (2≤n ∧ 0<d ∧ L.Pairwise (· < ·) ∧ n.size*d≤total (select n d L))

theorem safe (cert : ∀ h ∈ L, usable n d h=true → h.Prime ∧ Restriction n h)
    (pass : gate n d L=true) : n.Prime := by
  obtain ⟨two,hd,ord,score⟩ := of_decide_eq_true pass
  exact enough two hd (selected ord cert) score

theorem one (n h : ℕ) : usable n 1 h=true ↔ n^2 ≡ 1 [MOD h] := by
  rw [fits,mul_one]

end BitRace.OrbitEnd.Credit
