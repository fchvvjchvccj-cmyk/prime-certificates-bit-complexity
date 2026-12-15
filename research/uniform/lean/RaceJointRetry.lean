import RaceJointSeeds

/-! 在素数输入上，两侧命中事件可分开。合数输入的验证仍必须保留联合检查。 -/
namespace BitRace.OrbitEnd.Joint
open PlusTrace Credit

def hitX (w : Cert) (n x : ℕ) := decide ((x:ZMod n)^w.F=1 ∧
    (w.U.dedup.map (minus n w.F x)).prod ≠ 0)

def hitA (w : Cert) (n a : ℕ) := decide ((pair (a:ZMod n) w.H).1=2 ∧
    (w.L.dedup.map (delta n w.H a)).prod ≠ 0)

theorem splitPrime {w : Cert} {n : ℕ} (hp : n.Prime) (ok : w.layout n=true)
    (score : n.size≤total w.book) :
    w.run n=true ↔ hitX w n w.x=true ∧ hitA w n w.a=true := by
  let : Fact n.Prime := ⟨hp⟩
  rw [Cert.run,Cert.check,ok,Bool.true_and,decide_eq_true score,Bool.and_true]
  rw [Cert.layout,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,keys⟩ := ok
  rw [Tree.start,keys,List.map_cons,Cert.tests,decide_eq_true_eq,List.map_map,List.map_map,
    squaresEq,hitX,hitA,decide_eq_true_eq,decide_eq_true_eq]
  change (_ ∧ _ ∧ (_ * (w.L.dedup.map (delta n w.H w.a)).prod) ^ (2^depth n) ≠ 0) ↔ _
  rw [Ne,pow_eq_zero_iff (by positivity : (2:ℕ)^depth n≠0),mul_eq_zero]
  tauto

def xs (w : Cert) (n : ℕ) (G : Finset ℕ) := G.filter (fun g => hitX w n (genX n w.F g))
def ys (w : Cert) (n : ℕ) (S : Finset ℕ) := S.filter (fun s => hitA w n (genA n w.H s))

theorem grid {w : Cert} {n : ℕ} (hp : n.Prime) (ok : w.layout n=true)
    (score : n.size≤total w.book) (G S : Finset ℕ) :
    ((G ×ˢ S).filter fun z => (issue w n z.1 z.2).run n) = xs w n G ×ˢ ys w n S := by
  ext ⟨g,s⟩
  simp only [Finset.mem_filter,Finset.mem_product,xs,ys,
    splitPrime (w:=issue w n g s) hp ok score]
  change (_ ∧ (hitX w n (genX n w.F g)=true ∧ hitA w n (genA n w.H s)=true)) ↔ _
  tauto

end BitRace.OrbitEnd.Joint
