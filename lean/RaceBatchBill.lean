import RaceBatchTest

/-! 按当前系数列实现逐层计数。这里的乘法指 ZMod n 中的乘法，
    不含取负、加法、索引或约减的双栈费用。 -/
namespace BitRace.PlusTrace.Batch
variable {R : Type} [CommRing R]

def builds : Node R → ℕ
  | .leaf _ => 0
  | .fork _ l r => builds l+builds r+(modulus l).length*(modulus r).length

def descends : Node R → ℕ → ℕ
  | .leaf _,m => m
  | .fork _ l r,m =>
    let a := (modulus l).length
    let b := (modulus r).length
    (a+b)*m+descends l a+descends r b+1

theorem nonempty_reduce (m p : List R) (hp : 0 < p.length) :
    (reduce m p).length=m.length := by
  cases p with
  | nil => simp at hp
  | cons => rw [reduce,len_trim]

theorem joinLen (l r : Node R) : (modulus (branch l r)).length =
    (modulus l).length + (modulus r).length := len_join _ _

theorem buildLaw (f : ℕ → Node R) (d : ℕ)
    (hl : ∀ i, (modulus (f i)).length=d)
    (hb : ∀ i, 2*builds (f i)+d=d^2) (a e : ℕ) :
    (modulus (grow f a e)).length=d*2^e ∧
    2*builds (grow f a e)+d*2^e=(d*2^e)^2 := by
  induction e generalizing a with
  | zero => simp [grow,hl,hb]
  | succ e ih =>
    obtain ⟨h₁,h₂⟩ := ih a
    obtain ⟨h₃,h₄⟩ := ih (a+2^e)
    rw [grow,joinLen,h₁,h₃,pow_succ]
    constructor
    · ring
    · rw [branch,builds,h₁,h₃]
      nlinarith only [h₂,h₄]

theorem pointLaw (g : ℕ → R) (a e m : ℕ) :
    (modulus (points g a e)).length=2^e ∧
    2*builds (points g a e)+2^e=(2^e)^2 ∧
    descends (points g a e) m+1=2^e*m+(2^e)^2 := by
  have hl (b t : ℕ) : (modulus (points g b t)).length=2^t ∧
      2*builds (points g b t)+2^t=(2^t)^2 := by
    simpa [points] using buildLaw (fun i => Node.leaf (g i)) 1 (fun _ => rfl) (fun _ => rfl) b t
  refine ⟨(hl a e).1,(hl a e).2,?_⟩
  induction e generalizing a m with
  | zero => simp [points,grow,descends]
  | succ e ih =>
    rw [show points g a (e+1)=branch (points g a e) (points g (a+2^e) e) by rfl,
      branch,descends,(hl a e).1,(hl (a+2^e) e).1,pow_succ]
    nlinarith only [ih a (2^e),ih (a+2^e) (2^e)]

def bill (f g h : ℕ → R) (e : ℕ) :=
  let p := babies f g 0 e
  let t := points h 0 e
  3*2^e + builds p + builds t + descends t (full (modulus p)).length

theorem exactBill (f g h : ℕ → R) (e : ℕ) :
    2*bill f g h e+2=11*(2^e)^2+5*2^e := by
  have hb : (modulus (babies f g 0 e)).length=2*2^e ∧
      2*builds (babies f g 0 e)+2*2^e=(2*2^e)^2 :=
    buildLaw (fun i => branch (.leaf (f i)) (.leaf (g i))) 2
      (fun _ => rfl) (fun _ => rfl) 0 e
  have hd := pointLaw h 0 e (2*2^e+1)
  simp only [bill,full,List.length_append,List.length_cons,List.length_nil,scale,
    List.length_map,hb.1]
  nlinarith only [hb.2,hd.2.1,hd.2.2]

end BitRace.PlusTrace.Batch
