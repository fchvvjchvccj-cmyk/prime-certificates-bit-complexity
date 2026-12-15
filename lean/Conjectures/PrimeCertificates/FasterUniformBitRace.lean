import Conjectures.PrimeCertificates.FasterUniformBitRace.Reduction

namespace BitRace.D3

/-- 母题冻结原文。此处只为命题命名，不声明无条件证明。 -/
def Frozen : Prop := by
  classical
  exact
    let Bits := List Bool
    let Code := fun k : ℕ => Fin (k+1) → Fin 8 × Bool × (Option Bool → Fin (k+1))
    let run := fun (k : ℕ) (P : Code k) (coins : Bool) (n : ℕ) (w : Bits) (t : ℕ) =>
      let loop := Nat.rec (motive := fun _ => Fin (k+1) → Bits → Bits → Bits → Bits → Bits →
          Option (Bool × Bits))
        (fun _ _ _ _ _ _ => none)
        (fun _ recStep pc x y a b o =>
          let ins := P pc
          let bit := ins.2.1
          let jump := ins.2.2
          let go := recStep (jump none)
          match ins.1.val with
          | 0 => if coins && !y.isEmpty then none else some (bit,o.reverse)
          | 1 => recStep (jump x.head?) x.tail y a b o
          | 2 => if coins && y.isEmpty then none else recStep (jump y.head?) x y.tail a b o
          | 3 => go x y (bit::a) b o
          | 4 => recStep (jump a.head?) x y a.tail b o
          | 5 => go x y a (bit::b) o
          | 6 => recStep (jump b.head?) x y a b.tail o
          | _ => go x y a b (bit::o)) t
      loop 0 n.bits w [] [] []
    let edges := fun (b : ℕ) (xs : List ℕ) => (b::xs).zip xs
    let path := fun (b : ℕ) (xs : List ℕ) =>
      ((b::xs).getLast?.getD b) ≤ 64 ∧
      ∀ e ∈ edges b xs, 64 < e.1 ∧ e.1 / 2 + 2 ≤ e.2 ∧ e.2 < e.1
    let bill := fun (b : ℕ) (xs : List ℕ) (k : ℕ) =>
      ((edges b xs).map (fun e => e.1 * (e.2 - 1 + k))).sum
    let budget := fun b : ℕ => 8 * (3 + b * (6 * (b + 2) + 20))
    let miller := fun p : ℕ =>
      let d := (p-1) / 2^((p-1).factorization 2)
      let cap := min (p-2) ⌊2 * (Real.log p)^2⌋₊
      (cap-1) * (d.size-1) * p.size
    let weight := fun z : Bits => (1 : ℚ) / 2^z.length
    ∃ (k h : ℕ) (gen : Code k) (ver : Code h) (b₀ : ℕ)
      (Z : ℕ → Finset Bits) (out : ℕ → Bits → Bool × Bits) (g : ℕ → Bits → ℕ)
      (ans : ℕ → Bits → Bool × Bits) (v : ℕ → Bits → ℕ),
      let ok := fun (n : ℕ) => (Z n).filter (fun z => (out n z).1 = true)
      let G := fun (n : ℕ) =>
        ((Z n).sum (fun z => weight z * (g n z : ℚ))) / ((ok n).sum weight)
      65 ≤ b₀ ∧
      (∀ n, (Z n).sum weight = 1 ∧
        (∀ u ∈ Z n, ∀ w ∈ Z n, u <+: w → u = w) ∧
        (∀ z ∈ Z n,
          run k gen true n z (g n z) = some (out n z) ∧
          run k gen true n z (g n z - 1) = none) ∧
        (n.Prime → (ok n).Nonempty) ∧
        (∀ z ∈ ok n, let c := (out n z).2
          0 < c.length ∧ c.length ≤ budget n.size ∧ (ans n c).1 = true)) ∧
      (∀ n c, run h ver false n c (v n c) = some (ans n c) ∧
        run h ver false n c (v n c - 1) = none ∧
        ((ans n c).1 = true → n.Prime ∧ 0 < c.length ∧ c.length ≤ budget n.size)) ∧
      ∀ b ≥ b₀,
        (∃ p : ℕ, p.Prime ∧ p.size = b ∧
          ∀ r : ℕ, r.Prime → r.size = b → G r < (miller p : ℚ)) ∧
        (∃ xs, path b xs) ∧
        ∀ xs, path b xs →
          (∀ p : ℕ, p.Prime → p.size = b → G p < (bill b xs 1 : ℚ)) ∧
          (∀ (n : ℕ) (c : Bits), n.size = b → c.length ≤ budget b → v n c < bill b xs 0)

/-- 同一个 Miller 见证支配该位数所有素数的期望成本。 -/
theorem frozen_of_cm (w : MillerWitness) (h : HasWinner) : Frozen := by
  obtain ⟨k, l, gen, ver, b₀, g, v, hc, races⟩ := h
  exact ⟨k, l, gen, ver, b₀, OneBit.Z, OneBit.out, g, OneBit.ans, v,
    hc.1, hc.2.1, hc.2.2, fun b hb =>
      ⟨miller_of_cm w (hc.1.trans hb) (races b hb), races b hb⟩⟩

/-- 单台快速判定机是充分条件。两个前提均独立于旧算法的多项式界。 -/
theorem frozen_of_decider (w : MillerWitness) (h : FastDecider) : Frozen :=
  frozen_of_cm w (cm_of_decider h)

end BitRace.D3
