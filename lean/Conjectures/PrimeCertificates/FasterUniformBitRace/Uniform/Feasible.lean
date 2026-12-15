import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Words

namespace UniformPair.Flow

variable {I J : Type} {B f g : I → ℕ}

/-- 以同一外部输入尺寸为参数，允许任意固定多项式。 -/
def Bound (B f : I → ℕ) : Prop := ∃ d : ℕ, ∀ i, f i ≤ (B i + 2)^d

namespace Bound

theorem mono (h : Bound B f) (le : ∀ i, g i ≤ f i) : Bound B g := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d, fun i => (le i).trans (hd i)⟩

theorem const (k : ℕ) : Bound B (fun _ => k) :=
  ⟨k, fun _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem base (b : I → ℕ) : Bound b b :=
  ⟨1, fun i => by rw [pow_one]; omega⟩

theorem add (h : Bound B f) (k : Bound B g) : Bound B (fun i => f i + g i) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨max a b + 1, fun i => ?_⟩
  rw [pow_succ]
  have h1 := (ha i).trans (Nat.pow_le_pow_right (by omega) (le_max_left a b))
  have h2 := (hb i).trans (Nat.pow_le_pow_right (by omega) (le_max_right a b))
  exact (Nat.add_le_add h1 h2).trans (by rw [← mul_two]; gcongr; omega)

theorem mul (h : Bound B f) (k : Bound B g) : Bound B (fun i => f i * g i) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a+b, fun i => by rw [pow_add]; exact Nat.mul_le_mul (ha i) (hb i)⟩

theorem comp (h : Bound B f) (e : J → I) : Bound (fun j => B (e j)) (fun j => f (e j)) := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun j => hd _⟩

theorem scale (h : Bound B f) (a b : ℕ) : Bound B (fun i => a*f i+b) :=
  ((const a).mul h).add (const b)

end Bound

variable {G : I → Store} {x y : I → Bits}

/-- 不可变的输入环境和任意保护区。程序不能依赖输入数值或保护区内容。 -/
def Builds (B : I → ℕ) (G : I → Store) (x : I → Bits) :=
  ∀ d : ℕ, ∃ (p : Job) (t : I → ℕ), Bound B t ∧
    ∀ (i : I) (l r : Store), l.length = d →
      Run p (l ++ (G i ++ r)) (x i :: (l ++ (G i ++ r))) (t i)

structure Can (B : I → ℕ) (G : I → Store) (x : I → Bits) : Prop where
  small : Bound B (fun i => (x i).length)
  build : Builds B G x

namespace Can

theorem eq (h : Can B G x) (he : ∀ i, x i = y i) : Can B G y := funext he ▸ h

theorem const (w : Bits) : Can B G (fun _ => w) :=
  ⟨Bound.const _, fun _ => ⟨literal w, _, Bound.const _, fun _ _ _ _ => literal_ok w _⟩⟩

theorem comp (h : Can B G x) (e : J → I) :
    Can (fun j => B (e j)) (fun j => G (e j)) (fun j => x (e j)) := by
  refine ⟨h.small.comp e, fun d => ?_⟩
  obtain ⟨p,t,ht,hp⟩ := h.build d
  exact ⟨p,_,ht.comp e,fun j => hp (e j)⟩

theorem var (h : Bound B (fun i => (x i).length)) :
    Can B (fun i => x i :: G i) x := by
  refine ⟨h, fun d => ⟨dup d, _, h.scale 6 9, ?_⟩⟩
  exact fun i l r hl => dup_ok _ _ _ hl

theorem under (h : Can B G x) (z : I → Bits) : Can B (fun i => z i :: G i) x := by
  refine ⟨h.small, fun d => ?_⟩
  obtain ⟨p,t,ht,hp⟩ := h.build (d+1)
  refine ⟨p,t,ht,fun i l r hl => ?_⟩
  simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
    hp i (l ++ [z i]) r (by simp [hl])

theorem rev (h : Can B G x) : Can B G (fun i => (x i).reverse) := by
  refine ⟨by simpa using h.small, fun d => ?_⟩
  obtain ⟨p,t,ht,hp⟩ := h.build d
  exact ⟨.seq p Flow.rev, _, (ht.add (h.small.scale 6 15)).add (Bound.const 1),
    fun i l r hl => .seq (hp i l r hl) (rev_ok _ _)⟩

theorem push (b : Bool) (h : Can B G x) : Can B G (fun i => b :: x i) := by
  refine ⟨h.small.add (Bound.const 1), fun d => ?_⟩
  obtain ⟨p,t,ht,hp⟩ := h.build d
  exact ⟨.seq p (.put 0 b),_,(ht.add (Bound.const 1)).add (Bound.const 1),
    fun i l r hl => .seq (hp i l r hl) (Run.put (l := []) rfl)⟩

theorem tail (h : Can B G x) : Can B G (fun i => (x i).tail) := by
  refine ⟨h.small.mono (by simp), fun d => ?_⟩
  obtain ⟨p,t,ht,hp⟩ := h.build d
  exact ⟨.seq p (.pop 0 (fun _ => .skip)), _, (ht.add (Bound.const 2)).add (Bound.const 1),
    fun i l r hl => .seq (hp i l r hl) (Run.pop (l := []) (w := x i) rfl .skip)⟩


theorem cover (h : Can B G x) (z : I → Store) (d : ℕ) (hz : ∀ i, (z i).length = d) :
    Can B (fun i => z i ++ G i) x := by
  refine ⟨h.small, fun k => ?_⟩
  obtain ⟨p,t,ht,hp⟩ := h.build (k+d)
  refine ⟨p,t,ht,fun i l r hl => ?_⟩
  simpa only [List.append_assoc] using hp i (l ++ z i) r (by simp [hl, hz])

theorem branch (h : Can B G x) (c : Option Bool → Bool) {z : I → Bits}
    (yes : Can B G y) (no : Can B G z) :
    Can B G (fun i => if c (x i).head? then y i else z i) := by
  refine ⟨(yes.small.add no.small).mono (by intro i; split <;> omega), fun d => ?_⟩
  obtain ⟨a,t,ht,ha⟩ := h.build d
  obtain ⟨b,u,hu,hb⟩ := yes.build d
  obtain ⟨p,w,hw,hp⟩ := no.build d
  refine ⟨.seq a (.pop 0 (fun v => .seq (clear 0) (.seq .free (if c v then b else p)))),
    _, ((ht.add (h.small.scale 2 10)).add hu).add hw, fun i l r hl => ?_⟩
  have go : Run (if c (x i).head? then b else p) (l ++ (G i ++ r))
      ((if c (x i).head? then y i else z i) :: (l ++ (G i ++ r))) (u i + w i) := by
    split
    · exact (hb i l r hl).weaken (by omega)
    · exact (hp i l r hl).weaken (by omega)
  apply Run.weaken (.seq (ha i l r hl)
    (Run.pop (w := x i) (l := []) rfl
      (.seq (clear_ok (x i).tail [] _ rfl) (.seq .free go))))
  rw [List.length_tail]
  omega

end Can

def Extends (B : I → ℕ) (G : I → Store) (e : J → I) (H : J → Store) :=
  ∀ {x : I → Bits}, Can B G x → Can (fun j => B (e j)) H (fun j => x (e j))

def flag (b : Bool) : Bits := if b then [true] else []

theorem flag_out (b : Bool) : (flag b).head?.isSome = b := by cases b <;> rfl

theorem Can.ite {b : I → Bool} (hb : Can B G (fun i => flag (b i)))
    (yes : Can B G x) (no : Can B G y) :
    Can B G (fun i => if b i then x i else y i) :=
  (hb.branch Option.isSome yes no).eq (by intro i; rw [flag_out])

theorem bitlen (n : ℕ) : n.bits.length = n.size := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, List.length_cons, ih, Nat.size_bit]
    rw [Nat.bit_val]
    intro e
    have nz : n = 0 := by omega
    rw [h nz, Bool.toNat_true] at e
    omega

theorem Can.realize (a : ℕ → Bool)
    (ha : Can Nat.size (fun n => [n.bits.reverse]) (fun n => flag (a n))) :
    Many.Realizes a := by
  classical
  obtain ⟨p,t,ht,hp⟩ := ha.build 0
  let : Fintype (Loc p) := (List.finite_toSet (graph p)).fintype
  obtain ⟨d,hd⟩ := ((Bound.base Nat.size).scale 2 3).add ht
  refine ⟨Loc p, inferInstance, width p + 1, step p, label p .load, 2^d, d,
    by positivity, fun n => ?_⟩
  obtain ⟨j,hj,tr⟩ := compile p n.bits (flag (a n)) _ _ (hp n [] (List.replicate (width p) []) rfl)
  rw [flag_out] at tr
  refine ⟨j, hj.trans ?_, tr⟩
  rw [bitlen, ← mul_pow]
  apply le_trans _ (Nat.pow_le_pow_left (show n.size+2 ≤ 2*(n.size+1) by omega) d)
  exact le_trans (by omega : 2*n.size+1+(t n+2) ≤ 2*n.size+3+t n) (hd n)

end UniformPair.Flow
