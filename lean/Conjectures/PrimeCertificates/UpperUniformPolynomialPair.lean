import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.Decision

theorem Conjectures.PrimeCertificates.UpperUniformPolynomialPair : (by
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
    let budget := fun b : ℕ => 8 * (3 + b * (6 * (b + 2) + 20))
    ∃ (k h C d : ℕ) (gen : Code k) (ver : Code h), 0 < C ∧
      ∀ n : ℕ,
        let T := C*(n.size+1)^d
        (∃ c : Bits, run k gen true n [] T = some (decide n.Prime,c) ∧
          (n.Prime → 0 < c.length ∧ c.length ≤ budget n.size ∧
            ∃ o, run h ver false n c T = some (true,o))) ∧
        (∀ c : Bits, ∃ a o, run h ver false n c T = some (a,o) ∧
          (a = true → n.Prime ∧ 0 < c.length ∧ c.length ≤ budget n.size))) := by
  exact UniformPair.Flow.uniform
