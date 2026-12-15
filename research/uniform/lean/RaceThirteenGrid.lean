import RaceClaspGate
import HiddenCapture

/-! 三块同时捕获，平移参数可相异；固定窗口的严格位长余量。 -/
namespace BitRace.Thirteen
open Finset
variable {n F a x C D E i j k h t u v : ℕ}

private theorem weight (p l s z : ℕ) (d : l ∣ p) :
    (l:ℤ)^s ∣ (p:ℤ)^(s-z)*l^z := by
  apply dvd_trans _ (mul_dvd_mul (pow_dvd_pow_of_dvd (show (l:ℤ) ∣ p by exact_mod_cast d) (s-z))
    (dvd_refl _))
  rw [←pow_add]
  exact pow_dvd_pow _ (by omega)

theorem capture (A : ℤ → ℤ) (T : ℕ → ℤ)
    (ci : i ∣ C) (dj : j ∣ D) (ek : k ∣ E)
    (hit : x ≡ a [MOD F*(i*j*k)])
    (expand : ∀ z, A (a+z) = ∑ l ∈ range (h+1), T l*z^l)
    (coeff : ∀ l≤h, (F:ℤ)^(h-l)*C^(t-l)*D^(u-l)*E^(v-l) ∣ T l) :
    (F:ℤ)^h*i^t*j^u*k^v ∣ A x := by
  obtain ⟨z,hz⟩ := hit.symm.dvd
  push_cast at hz
  rw [show (x:ℤ)=a+F*(i*j*k)*z by linarith,expand]
  apply dvd_sum
  intro l hl
  have r := Nat.le_of_lt_succ (mem_range.mp hl)
  have pr := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (weight F F h l (dvd_refl _))
    (weight C i t l ci)) (weight D j u l dj)) (weight E k v l ek)
  apply dvd_trans pr
  rw [mul_pow,mul_pow,mul_pow,mul_pow]
  rw [show ((F:ℤ)^(h-l)*F^l)*(C^(t-l)*i^l)*(D^(u-l)*j^l)*(E^(v-l)*k^l)=
      (F^(h-l)*C^(t-l)*D^(u-l)*E^(v-l))*(F^l*(i^l*j^l*k^l):ℤ) by ring]
  rw [←mul_assoc (T l)]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (coeff l r) (dvd_refl _)) _

theorem complement {M p y r : ℕ} (fac : n=p*y) (hit : p ≡ n^r [MOD M])
    (per : n^6 ≡ 1 [MOD M]) (cp : n.Coprime M) (rr : r<6) :
    y ≡ n^((7-r)%6) [MOD M] := by
  have pc := cp.of_dvd_left (show p ∣ n from ⟨y,fac⟩)
  apply Nat.ModEq.cancel_left_of_coprime pc.symm.gcd_eq_one
  rw [←fac]
  apply Nat.ModEq.trans _ (hit.mul_right _).symm
  rw [←pow_add]
  rcases (show r+(7-r)%6=1 ∨ r+(7-r)%6=7 by omega) with h|h
  · rw [h,pow_one]
  · rw [h,pow_succ]
    simpa using (per.mul_right n).symm

theorem minimal (pos : 1<n)
    (loc : ∃ M, n.Coprime M ∧ n^6 ≡ 1 [MOD M] ∧ BitRace.Hex.InSix n M n.minFac ∧
      ∀ x : ℕ, 1<x → x^2≤n → x ∣ n → ¬ BitRace.Hex.InSix n M x) : n.Prime := by
  by_contra bad
  obtain ⟨_,_,_,h,e⟩ := loc
  exact e n.minFac (Nat.minFac_prime pos.ne').one_lt (Nat.minFac_sq_le_self (by omega) bad)
    (Nat.minFac_dvd n) h

-- 第一层以 n 的位长为统一尺度；两个分圆二次块共用后一条。
theorem firstBits {b w : ℕ} (hb : 65536≤b) (hw : 16384*w≤b+16383) :
    4097*13+2048*4097+896*897*b+(3200*3201-896*897)*(7*b/32)+3200*3201*w
        < 4096*4097*(11*(b-1)/64-1) ∧
    4097*13+2048*4097+384*385*(2*b)+(3712*3713-384*385)*(6*b/32)+3712*3713*w
        < 4096*4097*(11*(b-1)/64) := by omega

-- 第二层用 n、n²、n² 作上界，块下界按 b−2、2b−4、2b−3 计。
theorem finalBits {b w : ℕ} (hb : 65536≤b) (hw : 16384*w≤b+16383) :
    32*(4097*13+2048*4097+896*897*b+384*385*4*b+2048*2049*(b+w))
      < 32*(4096*4097*(11*(b-1)/64))+
        2*4097*(896*7*(b-2)+384*3*(2*b-4)+384*3*(2*b-3)) := by omega

theorem smallGridBits {b w : ℕ} (hb : 4096≤b) (hw : 2048*w≤b+2047) :
    105*7+52*105+24*25*b+(80*81-24*25)*(3*b/13)+80*81*w <
      104*105*(2*(b-1)/11) := by omega
end BitRace.Thirteen
