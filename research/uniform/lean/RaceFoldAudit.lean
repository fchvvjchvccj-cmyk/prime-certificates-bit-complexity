import RaceFoldVisit
import RaceFoldMark

/-! 第十一轮的精确位数对比、标记字验算和公理审计。 -/
namespace BitRace.PlusTrace.Fold.Audit

-- 只抄录对照组选宽公式，不假设外部定理。
def old (b r D : ℕ) :=
  let toll := fun h => 2+b.size+r+(r+(5+2*b.size))*h
  let h := Nat.findGreatest (fun h => (toll h+5)*2^h + D < b) b.size
  toll h+D/2^h+1

theorem benchmark :
    limit 131072 = 87386 ∧
    old 131072 3 87386 = 1014 ∧ old 131072 5 87386 = 1667 ∧
    Solo.word 131072 (Solo.level 131072 87382) = 1023 ∧
    width 131072 87382 0 = 921 ∧ width 131072 87386 7 = 970 := by
  decide +kernel

theorem focused {p d r : ℕ} [Fact p.Prime] (hb : p.size=131072)
    (hd : 0<d) (hs : d.size≤87382) (u : ZMod p) (hu : u≠0) (hr : r<8)
    (S : Finset ℕ) (sub : S ⊆ Finset.range (2^970))
    (bad : ∀ i ∈ S, ((mark 970 3 r i:ZMod p)*u)^12=1 ∨ ((mark 970 3 r i:ZMod p)*u)^d=1) :
    8*p.size*S.card ≤ 2^970 := by
  have hf : Fits p.size 87386 970 (3+4) 7 := by
    rw [hb]
    constructor <;> decide +kernel
  exact marked (by omega) hd (by omega) hf u hu hr S sub bad

#print axioms BitRace.PlusTrace.Fold.scaled
#print axioms BitRace.PlusTrace.Fold.rate
#print axioms BitRace.PlusTrace.Fold.fit
#print axioms BitRace.PlusTrace.Fold.exponent
#print axioms BitRace.PlusTrace.Fold.ready
#print axioms BitRace.PlusTrace.Fold.mapped
#print axioms BitRace.PlusTrace.Fold.either
#print axioms BitRace.PlusTrace.Fold.residue
#print axioms BitRace.PlusTrace.Fold.discard
#print axioms BitRace.PlusTrace.Fold.marked
#print axioms BitRace.PlusTrace.Fold.rewrite
#print axioms BitRace.PlusTrace.Fold.bounds
#print axioms BitRace.PlusTrace.Fold.reduced
#print axioms BitRace.PlusTrace.Fold.misses
#print axioms BitRace.PlusTrace.Fold.found
#print axioms BitRace.PlusTrace.Fold.Uniform.losses
#print axioms BitRace.PlusTrace.Fold.Uniform.profit
#print axioms BitRace.PlusTrace.Fold.frozen
#print axioms BitRace.PlusTrace.Fold.generate
#print axioms BitRace.PlusTrace.Fold.verify
#print axioms BitRace.PlusTrace.Fold.truncate
#print axioms BitRace.PlusTrace.Fold.reject
#print axioms BitRace.PlusTrace.Fold.primes
#print axioms BitRace.PlusTrace.Fold.account
#print axioms BitRace.PlusTrace.Fold.byStage
#print axioms BitRace.PlusTrace.Fold.latest
#print axioms BitRace.PlusTrace.Fold.Audit.benchmark
#print axioms BitRace.PlusTrace.Fold.Audit.focused

def huge : ℕ := 3091*2^4096+1
def sample (n : ℕ) :=
  let c := (Solo.select n).getD ⟨0,0,0,0⟩
  (n.size,c.E.size,Solo.length n, pick n,depth n.size c.E.size 0,
    width n.size (c.E.size+4) 7,Solo.accept n (if n=huge then 3 else 5))
#eval [34359738473,34359738451,34359738421,34359738599,39582418599937,
  79164837199873,83010348331692982273,332041393326771929089,91625968981,huge].map sample

def bench (b : ℕ) :=
  let D := limit b
  (b,D,Solo.word b (Solo.level b (D-4)),depth b (D-4) 0,width b (D-4) 0,
    depth b D 7,width b D 7)
#eval [4096,16384,65536,131072,262144,524288,1048576,2^24,2^30].map bench


#guard Solo.length huge == 256 && pick huge == 208 && Solo.accept huge 3
#guard Solo.select 91625968981 == none && pick 91625968981 == Solo.length 91625968981
#guard (List.range 4096).all fun n => pick n == Solo.length n && (Solo.accept n 1 == decide n.Prime)
#guard (List.range 8).all fun r => (List.range 256).all fun i =>
  mark 8 3 r i == 8*(2^11+8*i+r)+3

end BitRace.PlusTrace.Fold.Audit
