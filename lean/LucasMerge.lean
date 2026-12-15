import tools.e3.DuoXPack
import LucasSigned
/-! 直接复用双侧精确阶、同向余类和格终检。 -/
namespace LucasMerge
open BitRace.DualGate BitRace.LatticeEnd
variable {K : Type} [Field K] {Z t : K} {f h g p n : ℕ}

theorem roots (nz : Z ≠ 0) (ne : 1+Z ≠ 0) (nt : t ≠ 0) :
    let u := t*(1+Z)
    let v := t*(1+Z⁻¹)
    u+v=(2+Z+Z⁻¹)*t ∧ u*v=(2+Z+Z⁻¹)*t^2 ∧ u/v=Z ∧ u≠0 ∧ v≠0 := by
  dsimp
  have h : 1+Z⁻¹≠0 := by
    intro e
    apply ne
    linear_combination Z*e - (inv_mul_cancel₀ nz)
  refine ⟨by ring,by field_simp;ring,?_,mul_ne_zero nt ne,mul_ne_zero nt h⟩
  rw [div_eq_iff (mul_ne_zero nt h)];field_simp;ring

theorem aligned (cp : f.Coprime g) (diff : ¬ n ≡ 1 [MOD h])
    (a : p ≡ 1 [MOD f*h] ∨ p ≡ n [MOD f*h])
    (b : p ≡ 1 [MOD g*h] ∨ p ≡ n [MOD g*h]) :
    p ≡ 1 [MOD f*(g*h)] ∨ p ≡ n [MOD f*(g*h)] := by
  have j (x : ℕ) (u : p ≡ x [MOD f*h]) (v : p ≡ x [MOD g*h]) :
      p ≡ x [MOD f*(g*h)] := by
    have w := Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨u,v⟩
    rwa [Nat.lcm_mul_right,cp.lcm_eq_mul,mul_assoc] at w
  rcases a with a|a <;> rcases b with b|b
  · exact .inl (j _ a b)
  · exact (diff ((b.of_dvd (dvd_mul_left ..)).symm.trans (a.of_dvd (dvd_mul_left ..)))).elim
  · exact (diff ((a.of_dvd (dvd_mul_left ..)).symm.trans (b.of_dvd (dvd_mul_left ..)))).elim
  · exact .inr (j _ a b)

theorem merged {u v : K} (un : u≠0) (vn : v≠0) (a : 1≤n) (o : Odd n)
    (l : (u*v)^((n-1)/2) = -1) (r : (u/v)^((n+1)/2) = -1)
    (neg : Exact (u*v) f) (pos : Exact (u/v) h) (d : h ∣ n+1)
    (le : p≤n) (hp : p.Prime) (fr : u^p=u ∨ u^p=v)
    (cp : f.Coprime g) (diff : ¬ n ≡ 1 [MOD h])
    (lucas : p ≡ 1 [MOD g*h] ∨ p ≡ n [MOD g*h]) :
    p ≡ 1 [MOD f*(g*h)] ∨ p ≡ n [MOD f*(g*h)] :=
  aligned cp diff (classes un a (direction a o vn l r) neg pos d le hp fr) lucas

theorem finish {s b k J : ℕ} (a : 1<n) (co : n.Coprime (f*(g*h)))
    (cp : f.Coprime g) (diff : ¬ n ≡ 1 [MOD h])
    (e3 : ∀ q : ℕ, q.Prime → q ∣ n → q ≡ 1 [MOD f*h] ∨ q ≡ n [MOD f*h])
    (lucas : ∀ q : ℕ, q.Prime → q ∣ n → q ≡ 1 [MOD g*h] ∨ q ≡ n [MOD g*h])
    (small : n<2^b) (hk : 0<k) (cover : b≤J*k)
    (pack : ∀ j < J, j*k < b → Packet n (f*(g*h)) s b k j 1) : n.Prime :=
  oneClass a co (fun q r u => aligned cp diff (e3 q r u) (lucas q r u)) small hk cover pack

theorem adjust (R z : K) (a : ℕ) :
    R*(z*(R*z^2)^a)^2 = (R*z^2)^(2*a+1) := by
  rw [pow_succ _ (2*a),pow_mul];ring

end LucasMerge
