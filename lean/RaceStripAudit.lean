import RaceStripBill

/-! 回归检查包括立方界、末行和第二个提升值，以及动态入口两类大输入。 -/
namespace BitRace.PlusTrace.EuclidStrip.Audit

#print axioms EuclidStrip.possible_sq
#print axioms EuclidStrip.found
#print axioms EuclidStrip.clearProbe
#print axioms EuclidStrip.liftForm
#print axioms EuclidStrip.residue
#print axioms EuclidStrip.caught
#print axioms EuclidStrip.nextAlign
#print axioms EuclidStrip.det
#print axioms EuclidStrip.shrink
#print axioms EuclidStrip.narrow
#print axioms EuclidStrip.hit
#print axioms EuclidStrip.clear
#print axioms EuclidStrip.caughtDivisor
#print axioms EuclidStrip.exclude
#print axioms EuclidStrip.criterion
#print axioms EuclidStrip.joint
#print axioms EuclidStrip.minus
#print axioms EuclidStrip.via_iff
#print axioms EuclidStrip.choose_iff
#print axioms EuclidStrip.binary_eq
#print axioms EuclidStrip.all
#print axioms EuclidStrip.dynamic_iff
#print axioms EuclidStrip.early_eq
#print axioms EuclidStrip.skip
#print axioms EuclidStrip.correct
#print axioms EuclidStrip.Log.faithful
#print axioms EuclidStrip.Log.limit
#print axioms EuclidStrip.Log.fewer
#print axioms EuclidStrip.adapt
#print axioms EuclidStrip.unchanged
#print axioms EuclidStrip.missed
#print axioms EuclidStrip.Bill.limit
#print axioms EuclidStrip.Bill.digits
#print axioms EuclidStrip.Bill.reaches
#print axioms EuclidStrip.Bill.family

#guard (List.range 4096).all fun n => decideAll n == decide n.Prime

#guard 145=5*29 ∧ 4^3≤145 ∧ 4 ∣ 5-1 ∧ sieve 4 145=false
#guard 215=43*5 ∧ 215<6^3 ∧ 6 ∣ 43-1 ∧
  row 6 215 5 1 true=false ∧ row 6 215 1 1 false=false ∧ row 6 215 0 6 true=true
#guard 493=17*29 ∧ 493<8^3 ∧ 8 ∣ 17-1 ∧
  probe 493 64 5 1 true (base 8 493 5 1 true)=false ∧ row 8 493 5 1 true=true

/-- 只测试第一种提升值的错误变体。 -/
def firstOnly (L n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | 0,_,r,_,q,p => probe n (L^2) r q p (base L n r q p)
  | f+1,s,r,a,q,p => probe n (L^2) r q p (base L n r q p) ||
    (r != 0 && firstOnly L n f r (s%r) q (a+s/r*q) (!p))

#guard !firstOnly 8 493 8 8 5 0 1 true && sieve 8 493

def report (n : ℕ) :=
  let m := (n+1)/4
  let s := Route.ones (m-1).bits
  let u := m/2^s
  let j := Lift.depth n.size (n-1)
  let G := 3^j
  let L := 2^(s+2)*G
  let H := Cross.width (s+2) u G
  let z := fastRoot n
  (n.size,s+2,j,H,(Log.steps L n).length,Log.roots L n,useStrip n s u G,
    ((z^2+z+1).val==0),sieve L n,decideAll n)

def samples : List ℕ := [
  4738381338271635199,
  14148730862126920224468991,
  142586608414333163374663408713727,
  5885724644436753053145421814383679922765823,
  52477712140573920113791072551142890499648692268254101503,
  380156428972621598383223656459599478681646685259148687965845145420189062268096348159,
  2753910271508939408646097283178478031054893938896576889683990720434523682857010151282147651751306337271307829247]
def composites : List ℕ := [
  4738370737113231103,
  5885724644436631091622530877302594009563135,
  2753910271508939408646097283178478030175079924306019862056309358678799621533417761017828781941756621123290660863]
#eval samples.map report
#eval composites.map report
#eval [ (4,145),(6,215),(8,493) ].map fun (l,n) => (Log.steps l n).map fun (r,q,p) =>
  (r,q,p,probe n (l^2) r q p (base l n r q p),row l n r q p)

#guard samples.all fun n => decideAll n
#guard composites.all fun n => !(decideAll n)
#guard report 2753910271508939408646097283178478031054893938896576889683990720434523682857010151282147651751306337271307829247 ==
  (371,60,40,6516725007,61,3,true,true,false,true)
#guard report 2753910271508939408646097283178478030175079924306019862056309358678799621533417761017828781941756621123290660863 ==
  (371,60,40,6516725007,1,1,true,false,true,false)
#guard 2753910271508939408646097283178478030175079924306019862056309358678799621533417761017828781941756621123290660863 =
  14016833953562607293918185758734155777*196471634081745552248512280061541905745098721270468983990155023630016184319

end BitRace.PlusTrace.EuclidStrip.Audit
