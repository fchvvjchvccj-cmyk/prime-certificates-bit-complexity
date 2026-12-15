import RaceInlineFold

/-! 两侧共用累积量，第一项直接赋值。执行路径不构造剩余类列表，不执行末尾平方。 -/
namespace BitRace.OrbitEnd.Inline
open Joint PlusTrace Credit

variable {n : ℕ}

def seedFold {R : Type} [CommRing R] (f : ℕ → R) : List ℕ → R
  | [] => 1
  | u::us => us.foldl (fun c v => c*f v) (f u)

theorem seedEq {R : Type} [CommRing R] (f : ℕ → R) (l : List ℕ) :
    seedFold f l=(l.map f).prod := by
  have h (s : List ℕ) (c : R) : s.foldl (fun w v => w*f v) c=c*(s.map f).prod := by
    induction s generalizing c with
    | nil => simp
    | cons v s ih => rw [List.foldl_cons,ih,List.map_cons,List.prod_cons,mul_assoc]
  cases l with
  | nil => rfl
  | cons u us => rw [seedFold,h,List.map_cons,List.prod_cons]

def fused (w : Cert) (n : ℕ) :=
  let a := (w.a:ZMod n)
  let c := seedFold (minus n w.F w.x) w.U.dedup
  peel a (a,a^2-2) c w.t

def prepared (w : Cert) (n : ℕ) :=
  w.layout n && decide ((w.x:ZMod n)^w.F=1)

def check (w : Cert) (n : ℕ) :=
  prepared w n && (let v := fused w n; decide (v.1=2 ∧ v.2≠0))

def run (w : Cert) (n : ℕ) := check w n && decide (n.size≤total w.book)

variable {w : Cert}

theorem result (ok : w.layout n=true) :
    fused w n=((pair (w.a:ZMod n) w.H).1,mask n w.F w.x w.H w.a w.U w.L) := by
  rw [Cert.layout,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,keys⟩ := ok
  obtain ⟨b,bs,e,h⟩ := peelEq (w.a:ZMod n) w.t ((w.a:ZMod n),(w.a:ZMod n)^2-2)
    (seedFold (minus n w.F w.x) w.U.dedup)
  rw [←Tree.run,Tree.start,keys,List.map_cons,List.cons.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  rw [fused,h,pushEq,seedEq,List.map_map,List.map_map,mul_comm]
  rfl

theorem checkEq (w : Cert) (n : ℕ) : check w n=w.check n := by
  by_cases ok : w.layout n=true
  · have hv := ok
    rw [Cert.layout,decide_eq_true_eq] at hv
    obtain ⟨two,_,_,d,_,h,_,_,_,_,uf,_,lh,_,keys⟩ := hv
    simp only [check,prepared,ok,Bool.true_and,result ok,Cert.check,Tree.start,keys,
      List.map_cons,Cert.tests,List.map_map]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ squares (mask n w.F w.x w.H w.a w.U w.L) (depth n)≠0)
    constructor
    · rintro ⟨top,eq,ne⟩
      exact ⟨eq,top,(noSquares two d h uf lh top eq _).mpr ne⟩
    · rintro ⟨eq,top,ne⟩
      exact ⟨top,eq,(noSquares two d h uf lh top eq _).mp ne⟩
  · simp [check,prepared,Cert.check,ok]

theorem runEq (w : Cert) (n : ℕ) : run w n=w.run n := by rw [run,checkEq,Cert.run]

theorem sound (ok : run w n=true) : n.Prime := Cert.sound ((runEq w n).symm.trans ok)

end BitRace.OrbitEnd.Inline
