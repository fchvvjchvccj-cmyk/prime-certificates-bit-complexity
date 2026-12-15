import RaceJointMask

/-! 可执行的联合验证器。降阶乘积只做平方与非零检查，不对 n 求逆或取最大公因数。 -/
namespace BitRace.OrbitEnd.Joint
open Credit PlusTrace

structure Cert where
  F : ℕ
  x : ℕ
  H : ℕ
  a : ℕ
  r : ℕ
  drop : Bool
  U : List ℕ
  L : List ℕ
  t : Tree
  deriving Repr

namespace Cert

def book (w : Cert) := ledger w.F w.H w.r w.drop

def layout (w : Cert) (n : ℕ) := decide (
  2≤n ∧ n%2=1 ∧ 1<w.F ∧ w.F ∣ n-1 ∧ 1<w.H ∧ w.H ∣ n+1 ∧ w.F.Coprime w.H ∧
  1<w.r ∧ w.H ∣ w.r+1 ∧
  (if w.drop then Nat.Coprime 2 w.F ∧ Nat.Coprime 2 w.H ∧ w.r<2*w.F*w.H ∧
     2*w.F ∣ w.r-1 ∧ ¬w.r ∣ n else w.r<w.F*w.H ∧ w.F ∣ w.r-1) ∧
  w.U.prod=w.F ∧ (∀ u ∈ w.U, Nat.Prime u) ∧ w.L.prod=w.H ∧ (∀ u ∈ w.L, Nat.Prime u) ∧
  w.t.keys 1=w.H::w.L.dedup.map (w.H/·))

def tests (w : Cert) (n : ℕ) : List (ZMod n) → Bool
  | [] => false
  | z::zs =>
    let left := (w.U.dedup.map (minus n w.F w.x)).prod
    let right := (zs.map (fun u => u-2)).prod
    decide (z=2 ∧ (w.x:ZMod n)^w.F=1 ∧ squares (left*right) (depth n)≠0)

def check (w : Cert) (n : ℕ) := w.layout n && w.tests n (Tree.run (w.a:ZMod n) w.t)
def run (w : Cert) (n : ℕ) := w.check n && decide (n.size≤total w.book)

variable {w : Cert} {n : ℕ}

theorem checked (ok : w.check n=true) : Ready n w.F w.H w.r w.drop := by
  rw [check,layout,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨two,o,b,d,c,h,cp,r,hr,row,uf,up,lh,lp,keys⟩,v⟩ := ok
  rw [Tree.start,keys,List.map_cons,tests,decide_eq_true_eq] at v
  obtain ⟨eq,top,ne⟩ := v
  rw [List.map_map,List.map_map] at ne
  exact ⟨two,o,both two o b d uf up lh lp top eq ne,c,h,cp,r,hr,row⟩

theorem sound (ok : w.run n=true) : n.Prime := by
  rw [run,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact sufficient (checked ok.1) ok.2

end Cert
end BitRace.OrbitEnd.Joint
