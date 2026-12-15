import BitRace.Replay.CharacterPrime

/-! Hybrid certificates. Bare units, a signed quadratic condition
or an earlier scalar-label graph can be joined by a parity witness. -/
namespace BitRace.PowerClass.Sign
open Scalar
variable {n h k t : ℕ}

inductive Graph where
  | full (h : ℕ)
  | half (h u : ℕ) (D : ℤ) (w : Pair)
  | group (T : Shape) (a : ℕ → ℕ)
  | join (x y : Graph) (proof : Option Bridge)

namespace Graph

def base : Graph → ℕ
  | full h | half h _ _ _ => h
  | group S _ => S.base
  | join x y _ => Nat.lcm x.base y.base

def Valid (n t : ℕ) : Graph → Prop
  | full h => 1 < h ∧ n.Coprime h ∧ period n h = h.totient
  | half h u D w => Half n h u D ∧ Verified n D w
  | group T a => Triangular.Valid n t a T
  | join x y p => Valid n t x ∧ Valid n t y ∧ Connected n x.base y.base p

theorem restrict {G : Graph} (odd : Odd n) (ok : Valid n t G) : Restricts n G.base := by
  induction G with
  | full h => exact Local.sound (u := none) ok
  | half h u D w => exact ok.1.cut odd ok.2
  | group T a => exact Shape.force (Triangular.sub ok)
  | join _ _ _ ih jh => exact merge odd (ih ok.1) (jh ok.2.1) ok.2.2

theorem half_exists (pr : h.Prime) (ho : Odd h) (hp : n.Prime) (odd : Odd n)
    (cop : n.Coprime h) (size : h.totient = 2*period n h) (t : ℕ) :
    ∃ u < 2*h, ∃ w, Valid n t (.half h u (signed h) w) := by
  obtain ⟨u,bound,data⟩ := half_test pr ho odd cop size
  obtain ⟨w,ok⟩ := data.available hp
  exact ⟨u,bound,w,data,ok⟩

theorem two_full (qh : h.Prime) (rk : k.Prime) (o : Odd h) (r : Odd k)
    (hp : n.Prime) (odd : Odd n) (l : n.Coprime h) (s : n.Coprime k)
    (f : period n h = h.totient) (g : period n k = k.totient)
    (overlap : Nat.gcd (period n h) (period n k) ∣ 2) (t : ℕ) :
    ∃ w, Valid n t (.join (.full h) (.full k) (some ⟨signed h,signed k,w⟩)) := by
  obtain ⟨w,j⟩ := cheap hp (both qh rk o r odd l s f g) overlap
  exact ⟨w,⟨qh.one_lt,l,f⟩,⟨rk.one_lt,s,g⟩,j⟩

end Graph

def End (n h : ℕ) :=
  (n < h^2 ∧ Clean n h) ∨ ∃ N D E B,
    Centred.Form n N h D E B ∧ Centred.Work n h D E B

def Found (n t : ℕ) := Odd n ∧ 2 ≤ n ∧ ∃ G, Graph.Valid n t G ∧ End n G.base

theorem sound (hit : Found n t) : n.Prime := by
  obtain ⟨odd,two,G,ok,finish⟩ := hit
  have all := Graph.restrict odd ok
  rcases finish with ⟨hi,clear⟩|⟨N,D,E,B,fm,job⟩
  · exact exclude two hi all clear
  have sg : Centred.Compatible n G.base := by
    refine ⟨N,fm.sign,D+G.base*E,?_⟩
    rw [fm.expand]
    ring
  apply Centred.prime two fm _ job
  exact fun _ pp dvd => Centred.usable sg (all.2.2 _ pp dvd)

theorem supply (hp : n.Prime) (hb : 131072 ≤ n.size) (ok : Ready n t) : Found n t := by
  obtain ⟨T,a,two,proof,wide,clear⟩ := Triangular.available hp hb ok
  exact ⟨Dispatch.Job.no_even_prime hp (by omega),two,.group T a,proof,Or.inl ⟨wide,clear⟩⟩

end BitRace.PowerClass.Sign
