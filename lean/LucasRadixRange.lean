import LucasRadix
/-! 有符号整数除法，两个折叠步骤都使用欧氏余数。 -/
namespace LucasRadix
variable {Z d f x y : ℤ}

def sweep (Z d f : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (v.1%Z+d*(v.2/Z), v.1/Z+v.2%Z-f*(v.2/Z))

theorem sweepValue {n : ℕ} (hz : (Z:ZMod n)^2+f*Z=d) (v : ℤ × ℤ) :
    let u := sweep Z d f v
    (v.1:ZMod n)+v.2*Z=u.1+u.2*(Z:ZMod n) := by
  dsimp [sweep]
  push_cast
  have e (a : ℤ) : (a:ZMod n)=(↑(a%Z):ZMod n)+Z*↑(a/Z) := by
    rw [←Int.cast_mul,←Int.cast_add,Int.emod_add_mul_ediv]
  rw [e v.1,e v.2]
  exact fold _ _ _ _ _ _ _ hz

theorem splitBound (p : 0<Z) (a m : ℤ) (h : |a|≤ m * Z) : |a/Z|≤ m := by
  obtain ⟨l,r⟩ := abs_le.mp h
  rw [abs_le]
  constructor
  · rw [Int.le_ediv_iff_mul_le p,neg_mul];exact l
  · rw [←Int.lt_add_one_iff,Int.ediv_lt_iff_lt_mul p,add_mul];omega

theorem sweepBound (p : 0<Z) (a : |d|≤768) (b : |f|≤3376)
    (m : ℤ) (v : ℤ × ℤ) (u : |v.1|≤ m * Z) (w : |v.2|≤ m * Z) :
    |(sweep Z d f v).1|≤Z+3377 * m ∧ |(sweep Z d f v).2|≤Z+3377 * m := by
  have i := splitBound p _ _ u
  have j := splitBound p _ _ w
  have k := abs_nonneg (v.2/Z)
  have l := mul_le_mul a j k (by decide)
  have r := mul_le_mul b j k (by decide)
  rw [←abs_mul,abs_le] at l r
  have t (x : ℤ) := And.intro (Int.emod_nonneg x p.ne') (Int.emod_lt_of_pos x p)
  have g := t v.1
  have h := t v.2
  rw [abs_le] at i
  dsimp only [sweep]
  rw [abs_le,abs_le];omega

theorem bounded (p : 200000000000≤Z) (a : |d|≤768) (b : |f|≤3376)
    (v : ℤ × ℤ) (u : |v.1|≤14000*Z*Z) (w : |v.2|≤14000*Z*Z) :
    let z := sweep Z d f (sweep Z d f v)
    |z.1|≤2*Z ∧ |z.2|≤2*Z := by
  obtain ⟨i,j⟩ := sweepBound (Z:=Z) (by omega) a b _ v u w
  have g := sweepBound (Z:=Z) (by omega) a b 48000000 (sweep Z d f v) (by omega) (by omega)
  dsimp only;constructor <;> omega

theorem raw (p : 1≤Z) (a : |d|≤768) (b : |f|≤3376)
    (u : |x|≤2*Z) (v : |y|≤2*Z) :
    |x*x+d*(y*y)|≤14000*Z*Z ∧ |2*(x*y)-f*(y*y)|≤14000*Z*Z := by
  have j := mul_le_mul v v (abs_nonneg _) (by omega)
  have i := mul_le_mul u u (abs_nonneg _) (by omega)
  have l := mul_le_mul u v (abs_nonneg _) (by omega)
  have r := mul_le_mul a j (by positivity) (by decide)
  have s := mul_le_mul b j (by positivity) (by decide)
  rw [←abs_mul,abs_le] at i l
  rw [←abs_mul,←abs_mul,abs_le] at r s
  rw [abs_le,abs_le]
  constructor <;> constructor <;> nlinarith

end LucasRadix
