import BSDGaussianThetaTransformation

/-!
# The central orders of y² = x³ − 25x over ℚ and ℚ(i)

This file identifies every rational Hasse–Weil coefficient with a finite sum
over primary Gaussian integers of the given norm. At split primes the Frobenius
trace comes from the norm and primary congruence of a quartic-quadratic Jacobi
sum. Multiplication by the two conjugate Gaussian prime factors gives the
split-prime coefficient recurrence by inclusion–exclusion. An inert prime
divides both coordinates of a Gaussian integer whose norm it divides.
These facts also give the prime-power and coprime-part recurrences. At 2 and 5
the primary coefficients vanish on all positive prime multiples.

The imported signed Poisson inversion and positive logarithmic moment then
give an entire rational continuation with a simple zero at 1. Its square is
an entire continuation over ℚ(i) and has a zero of order two. The final
inequalities compare these exact orders to the Mordell–Weil rank on the
actual curves. They hold for every agreeing meromorphic continuation.

The primary generator formula is described by Guo, Ye and Yin, §2,
https://arxiv.org/abs/2505.13133. The proof here derives it from elliptic
point counts, the finite-field and Jacobi-sum theorems in Mathlib, and
Gaussian factorization. Dependencies and credits for the analytic and
Mordell–Weil arguments are in the imports.
-/

namespace BSDGaussianJacobi
open Finset

abbrev i : GaussianInt := ⟨0,1⟩
abbrev lambda : GaussianInt := 1+i

theorem i_sq : i^2 = -1 := by decide

theorem quartic_factor {z : GaussianInt} (hz : z^4 = 1) : lambda ∣ z-1 := by
  have h : (z^2-1)*(z^2+1) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp h with h | h
  · have h' : z^2 = 1 := sub_eq_zero.mp h
    rcases sq_eq_one_iff.mp h' with rfl | rfl
    · simp
    · exact ⟨i*lambda, by decide⟩
  · have h' : (z-i)*(z+i) = 0 := by linear_combination h - i_sq
    rcases mul_eq_zero.mp h' with h' | h'
    · obtain rfl := sub_eq_zero.mp h'
      exact ⟨i, by decide⟩
    · have he : z = -i := eq_neg_of_add_eq_zero_left h'
      subst z
      exact ⟨-1, by decide⟩

theorem quadratic_factor {z : GaussianInt} (hz : z^2 = 1) : lambda^2 ∣ z-1 := by
  rcases sq_eq_one_iff.mp hz with rfl | rfl
  · simp
  · exact ⟨i, by decide⟩

/-- A quartic-quadratic Jacobi sum over a finite field of size 1 modulo 4
is congruent to -1 modulo the cube of 1+i. -/
theorem jacobi_primary {F : Type*} [Field F] [Fintype F]
    (χ ψ : MulChar F GaussianInt) (hχ : χ^4 = 1) (hψ : ψ^2 = 1)
    (ntχ : χ ≠ 1) (ntψ : ψ ≠ 1) (hc : Fintype.card F % 4 = 1) :
    lambda^3 ∣ jacobiSum χ ψ + 1 := by
  classical
  have term (x : F) : lambda^3 ∣ (χ x-1)*(ψ (1-x)-1) := by
    by_cases hx : x=0
    · simp [hx]
    by_cases h₁ : x=1
    · simp [h₁]
    have a : χ x ^ 4 = 1 := by
      rw [← χ.pow_apply' (by decide : 4 ≠ 0), hχ, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
    have b : ψ (1-x) ^ 2 = 1 := by
      rw [← ψ.pow_apply' (by decide : 2 ≠ 0), hψ,
        MulChar.one_apply (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h₁)))]
    obtain ⟨a',ha⟩ := quartic_factor a
    obtain ⟨b',hb⟩ := quadratic_factor b
    exact ⟨a'*b', by rw [ha,hb]; ring⟩
  have hd : lambda^3 ∣ ∑ x : F, (χ x-1)*(ψ (1-x)-1) :=
    Finset.dvd_sum (fun x _ => term x)
  have hψsum : (∑ x : F, ψ (1-x)) = 0 :=
    ((Equiv.subLeft (1:F)).sum_comp ψ).trans (MulChar.sum_eq_zero_of_ne_one ntψ)
  have he : (∑ x : F, (χ x-1)*(ψ (1-x)-1)) = jacobiSum χ ψ + Fintype.card F := by
    simp_rw [show ∀ a b : GaussianInt, (a-1)*(b-1) = a*b-a-b+1 by intros; ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, MulChar.sum_eq_zero_of_ne_one ntχ,
      hψsum, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_one]
    rfl
  rw [he] at hd
  have hcard : Fintype.card F = 4*(Fintype.card F/4) + 1 := by omega
  have hdiv4 : lambda^3 ∣ (4:GaussianInt) := ⟨-lambda, by decide⟩
  have hdiff : lambda^3 ∣ (Fintype.card F : GaussianInt) - 1 := by
    nth_rw 1 [hcard]
    push_cast
    simpa using dvd_mul_of_dvd_left hdiv4 ((Fintype.card F / 4 : ℕ) : GaussianInt)
  convert dvd_sub hd hdiff using 1
  ring

/-- The prime above two selects exactly the primary representative used in the lattice sum. -/
theorem primary_coordinates {J : GaussianInt} (h : lambda^3 ∣ J+1) :
    (-J).re % 2 = 1 ∧ (-J).im % 2 = 0 ∧ ((-J).re + (-J).im) % 4 = 1 := by
  obtain ⟨z,hz⟩ := h
  have he : J = lambda^3*z - 1 := by linear_combination hz
  rw [he]
  have hcube : lambda^3 = (⟨-2,2⟩ : GaussianInt) := by decide
  rw [hcube]
  obtain ⟨a,b⟩ := z
  change (-((-2)*a + (-1)*2*b - 1)) % 2 = 1 ∧
    (-((-2)*b + 2*a - 0)) % 2 = 0 ∧
    ((-((-2)*a + (-1)*2*b - 1)) + (-((-2)*b + 2*a - 0))) % 4 = 1
  omega

#print axioms primary_coordinates
#print axioms jacobi_primary
end BSDGaussianJacobi

namespace BSDGaussianJacobi
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem i_primitive : IsPrimitiveRoot i 4 := by
  refine ⟨by decide, fun m hm => Complex.isPrimitiveRoot_I.dvd_of_pow_eq_one m ?_⟩
  have he : GaussianInt.toComplex i = Complex.I := by
    change ((⟨0,1⟩ : GaussianInt) : ℂ) = Complex.I
    simp [GaussianInt.toComplex_def']
  rw [← he, ← map_pow, hm, map_one]

noncomputable def quad (F : Type*) [Field F] [Fintype F] [DecidableEq F] : MulChar F GaussianInt :=
  (quadraticChar F).ringHomComp (Int.castRingHom GaussianInt)

@[simp] theorem quad_apply (x : F) : quad F x = (quadraticChar F x : GaussianInt) := rfl

theorem quad_nt (hF : ringChar F ≠ 2) : quad F ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom GaussianInt) (Int.cast_injective (α := GaussianInt))).mpr (quadraticChar_ne_one hF)

theorem quad_quadratic : (quad F).IsQuadratic :=
  (quadraticChar_isQuadratic F).comp _

omit [DecidableEq F] in
theorem quadratic_unique {χ ψ : MulChar F GaussianInt} (hχ : χ^2=1) (hψ : ψ^2=1)
    (ntχ : χ ≠ 1) (ntψ : ψ ≠ 1) : χ = ψ := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have value (φ : MulChar F GaussianInt) (hφ : φ^2=1) (ntφ : φ≠1) : φ g = -1 := by
    have a : φ g ^ 2 = 1 := by rw [← φ.pow_apply_coe, hφ, MulChar.one_apply_coe]
    refine (sq_eq_one_iff.mp a).resolve_left ?_
    intro h
    exact ntφ ((MulChar.eq_iff hg _ _).mpr (h.trans (MulChar.one_apply_coe g).symm))
  exact (MulChar.eq_iff hg _ _).mpr ((value χ hχ ntχ).trans (value ψ hψ ntψ).symm)

omit [DecidableEq F] in
theorem not_two (hc : Fintype.card F % 4 = 1) : ringChar F ≠ 2 := by
  intro h
  have := FiniteField.even_card_of_char_two h
  omega

theorem exists_quartic (hc : Fintype.card F % 4 = 1) :
    ∃ χ : MulChar F GaussianInt, orderOf χ = 4 ∧ χ^2 = quad F := by
  have hd : 4 ∣ Fintype.card F - 1 := by omega
  obtain ⟨χ,hχ⟩ := MulChar.exists_mulChar_orderOf F hd i_primitive
  have h4 : χ^4=1 := hχ ▸ pow_orderOf_eq_one χ
  refine ⟨χ,hχ,quadratic_unique (by rw [← pow_mul]; exact h4) quad_quadratic.sq_eq_one ?_ (quad_nt (not_two hc))⟩
  intro h
  have h' := orderOf_dvd_of_pow_eq_one h
  rw [hχ] at h'
  omega

theorem square_sum (hF : ringChar F ≠ 2) (f : F → GaussianInt) :
    (∑ v : F, f (v^2)) = ∑ t : F, (quad F t + 1) * f t := by
  classical
  calc
    _ = ∑ v : F, ∑ t : F, if v^2=t then f t else 0 := by simp
    _ = ∑ t : F, ∑ v : F, if v^2=t then f t else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro t _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have h := quadraticChar_card_sqrts hF t
      change _ = (quadraticChar F t : GaussianInt) + 1
      have hx : ((Finset.univ.filter (fun a : F => a^2 = t)).card : ℤ) = quadraticChar F t + 1 := by
        simpa [Set.toFinset_ofPred] using h
      exact_mod_cast hx

omit [DecidableEq F] in
/-- Conjugating an individual Gaussian character value agrees with character inversion. -/
theorem inverse_val (χ : MulChar F GaussianInt) (x : F) : χ⁻¹ x = star (χ x) := by
  let ι := GaussianInt.toComplex
  apply GaussianInt.toComplex_injective
  have h := MulChar.star_apply' (χ.ringHomComp ι) x
  rw [MulChar.ringHomComp_inv] at h
  change (χ⁻¹ x : ℂ) = ((star (χ x) : GaussianInt) : ℂ)
  rw [GaussianInt.toComplex_star]
  exact h.symm

theorem twist_sum (d : F) (hd : d ≠ 0) :
    (∑ x : F, quadraticChar F (x^3-d^2*x)) =
      quadraticChar F d * ∑ x : F, quadraticChar F (x^3-x) := by
  have e := Equiv.sum_comp (Equiv.mulLeft₀ d hd) (fun x : F => quadraticChar F (x^3-d^2*x))
  rw [← e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change quadraticChar F ((d*x)^3-d^2*(d*x)) = _
  rw [show (d*x)^3-d^2*(d*x) = d^2*(d*(x^3-x)) by ring, map_mul,
    quadraticChar_sq_one' hd, one_mul, map_mul]

theorem split_sum (hc : Fintype.card F % 4 = 1) (χ : MulChar F GaussianInt)
    (hs : χ^2 = quad F) :
    ((∑ x : F, quadraticChar F (x^3-x) : ℤ) : GaussianInt) =
      jacobiSum χ (quad F) + jacobiSum χ⁻¹ (quad F) := by
  have hm : quad F (-1) = 1 := by
    have hn : (-1:F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    rw [quad_apply, (quadraticChar_one_iff_isSquare hn).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by omega))]
    simp
  have H (x : F) : quad F (x^3-x) = χ (x^2) * quad F (1 - x^2) := by
    rw [show x^3-x = (-1)*x*(1-x^2) by ring, map_mul, map_mul, hm, one_mul, map_pow,
      ← χ.pow_apply' (by decide : 2 ≠ 0), hs]
  have hinv : χ * quad F = χ⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    calc
      χ * quad F * χ = quad F * quad F := by rw [← hs, pow_two]; ac_rfl
      _ = 1 := by rw [← sq, quad_quadratic.sq_eq_one]
  calc
    _ = ∑ x : F, quad F (x^3-x) := by simp only [Int.cast_sum,quad_apply]
    _ = ∑ x : F, χ (x^2) * quad F (1-x^2) := by simp only [H]
    _ = ∑ u : F, (quad F u + 1) * (χ u * quad F (1-u)) :=
      square_sum (not_two hc) (fun u => χ u * quad F (1-u))
    _ = _ := by
      rw [jacobiSum,jacobiSum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      have hi : χ u * quad F u = χ⁻¹ u := congrArg (fun φ : MulChar F GaussianInt => φ u) hinv
      rw [← hi]
      ring

#print axioms exists_quartic
#print axioms split_sum
end BSDGaussianJacobi

open Finset
namespace BSDGaussianJacobi
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem conjugate_jacobi (χ : MulChar F GaussianInt) :
    jacobiSum χ⁻¹ (quad F) = star (jacobiSum χ (quad F)) := by
  simp only [jacobiSum, star_sum, star_mul, quad_apply, star_intCast, inverse_val]
  apply sum_congr rfl
  intro x _
  exact mul_comm _ _

omit [DecidableEq F] in
theorem jacobi_norm {χ ψ : MulChar F GaussianInt} (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (hprod : χ * ψ ≠ 1) :
    jacobiSum χ ψ * jacobiSum χ⁻¹ ψ⁻¹ = (Fintype.card F : GaussianInt) := by
  let ι := GaussianInt.toComplex
  have se (φ : MulChar F GaussianInt) (h : φ≠1) : φ.ringHomComp ι ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff GaussianInt.toComplex_injective).mpr h
  have diff : ringChar ℂ ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact (CharP.ringChar_ne_zero_of_finite F).symm
  have eq := jacobiSum_mul_jacobiSum_inv diff (se χ hχ) (se ψ hψ)
    (by simpa only [← MulChar.ringHomComp_mul] using se (χ*ψ) hprod)
  rw [MulChar.ringHomComp_inv, MulChar.ringHomComp_inv, jacobiSum_ringHomComp,
    jacobiSum_ringHomComp] at eq
  apply GaussianInt.toComplex_injective
  simpa only [map_mul,map_natCast] using eq

/-- For every split finite field, the untwisted character sum is minus twice
the real coordinate of a primary Gaussian integer of norm the field size. -/
theorem split_primary_trace (hc : Fintype.card F % 4 = 1) :
    ∃ π : GaussianInt, π.re^2 + π.im^2 = Fintype.card F ∧ π.re % 2 = 1 ∧
      π.im % 2 = 0 ∧ (π.re + π.im) % 4 = 1 ∧
      (∑ x : F, quadraticChar F (x^3-x)) = -2*π.re := by
  obtain ⟨χ,ho,hs⟩ := exists_quartic hc
  have hχ : χ ≠ 1 := by rintro rfl; simp at ho
  have hψ := quad_nt (not_two hc)
  have h4 : χ^4=1 := ho ▸ pow_orderOf_eq_one χ
  have nt : χ * quad F ≠ 1 := by
    intro h
    have h3 : χ ^ 3 = 1 := by rw [pow_succ, hs, mul_comm, h]
    have := orderOf_dvd_of_pow_eq_one h3
    rw [ho] at this
    omega
  let J := jacobiSum χ (quad F)
  have norm := jacobi_norm hχ hψ nt
  rw [quad_quadratic.inv,conjugate_jacobi] at norm
  have hcoord := primary_coordinates (jacobi_primary χ (quad F) h4 quad_quadratic.sq_eq_one hχ hψ hc)
  have hsum := split_sum hc χ hs
  rw [conjugate_jacobi] at hsum
  refine ⟨-J, ?_, hcoord.1, hcoord.2.1, hcoord.2.2, ?_⟩
  · change J*star J = _ at norm
    have he := congrArg Zsqrtd.re norm
    change J.re*J.re + (-1)*J.im*(-J.im) = (Fintype.card F : ℤ) at he
    change (-J.re)^2 + (-J.im)^2 = _
    nlinarith
  · have he := congrArg Zsqrtd.re hsum
    change (∑ x : F, quadraticChar F (x^3-x)) = J.re+J.re at he
    change _ = -2*(-J.re)
    linarith

open WeierstrassCurve WeierstrassCurve.Affine in
theorem curve_trace (hc : Fintype.card F % 4 = 1) (W : WeierstrassCurve F) [W.IsElliptic]
    (d : F) (hd : d ≠ 0) (h1 : W.a₁=0) (h2 : W.a₂=0) (h3 : W.a₃=0)
    (h4 : W.a₄ = -d^2) (h6 : W.a₆=0) :
    ∃ π : GaussianInt, π.re^2 + π.im^2 = Fintype.card F ∧ π.re % 2 = 1 ∧
      π.im % 2 = 0 ∧ (π.re + π.im) % 4 = 1 ∧
      (Fintype.card F:ℤ) + 1 - Nat.card W.toAffine.Point = 2 * quadraticChar F d * π.re := by
  classical
  obtain ⟨π, hn, hp, he, hpr, ht⟩ := split_primary_trace hc
  refine ⟨π,hn,hp,he,hpr,?_⟩
  let g := fun x : F => x^3-d^2*x
  let e : W.toAffine.Point ≃ Option (Σ x:F,{y : F // y^2 = g x}) :=
    W.toAffine.pointEquiv.trans ((Equiv.subtypeProdEquivSigmaSubtype W.toAffine.Equation).trans
      (Equiv.sigmaCongrRight fun x => Equiv.subtypeEquivProp (by
        ext y
        simp [equation_iff,g,h1,h2,h3,h4,h6,sub_eq_add_neg]))).optionCongr
  have fiber (x : F) : (Fintype.card {y : F // y^2 = g x} : ℤ) = quadraticChar F (g x)+1 := by
    simpa [Fintype.card_subtype] using quadraticChar_card_sqrts (not_two hc) (g x)
  have htot := twist_sum d hd
  rw [ht] at htot
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_sigma]
  push_cast
  simp only [fiber, Finset.sum_add_distrib, g, htot, Finset.sum_const, Finset.card_univ, nsmul_one]
  ring

#print axioms split_primary_trace
#print axioms curve_trace
end BSDGaussianJacobi

namespace BSDGaussianArithmetic
open BSDGaussianJacobi

def Primary (z : GaussianInt) : Prop :=
  z.re % 2 = 1 ∧ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 1

instance (z : GaussianInt) : Decidable (Primary z) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem norm_eq (z : GaussianInt) : z.norm = z.re^2 + z.im^2 := by
  change z.re*z.re - (-1)*z.im*z.im = _
  ring

theorem primary_iff (z : GaussianInt) : Primary z ↔ lambda^3 ∣ z-1 := by
  constructor
  · rintro ⟨hx,hy,hs⟩
    refine ⟨⟨(1-z.re+z.im)/4,(1-z.re-z.im)/4⟩, ?_⟩
    rw [show lambda^3 = (⟨-2,2⟩ : GaussianInt) by decide]
    apply Zsqrtd.ext <;> simp only [Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_one,Zsqrtd.im_one,
      Zsqrtd.re_mul,Zsqrtd.im_mul] <;> omega
  · intro h
    have hd : lambda^3 ∣ (-z)+1 := by
      rw [show -z+1 = -(z-1) by ring]
      exact dvd_neg.mpr h
    simpa [Primary] using primary_coordinates hd

theorem primary_star_iff (z : GaussianInt) : Primary (star z) ↔ Primary z := by
  change (z.re % 2=1 ∧ (-z.im)%2=0 ∧ (z.re+-z.im)%4=1) ↔ _
  unfold Primary
  omega

theorem primary_mul_iff {a : GaussianInt} (ha : Primary a) (b : GaussianInt) :
    Primary (a*b) ↔ Primary b := by
  have h := dvd_mul_of_dvd_left ((primary_iff a).mp ha) b
  rw [primary_iff,primary_iff]
  constructor
  · intro hb
    convert dvd_sub hb h using 1
    ring
  · intro hb
    convert dvd_add h hb using 1
    ring

theorem primary_one : Primary 1 := by decide

theorem norm_one_primary {u : GaussianInt} (h : u.norm=1) (hpr : Primary u) : u=1 := by
  rw [norm_eq] at h
  obtain ⟨ha,hb,hs⟩ := hpr
  have a : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg u.im]
  have b : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg u.re]
  apply Zsqrtd.ext
  · change u.re = 1
    omega
  · change u.im = 0
    omega

theorem prime_of_norm {z : GaussianInt} {p : ℕ} (hp : p.Prime) (hn : z.norm = p) : Prime z := by
  apply Irreducible.prime
  constructor
  · intro hu
    have hh := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) z).mpr hu
    rw [hn] at hh
    have := hp.one_lt
    omega
  · intro a b h
    have e : p = a.norm.natAbs * b.norm.natAbs := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ←h, hn, Int.natAbs_natCast]
    have alt := hp.prime.irreducible.isUnit_or_isUnit e
    simpa only [Nat.isUnit_iff, Zsqrtd.norm_eq_one_iff] using alt

theorem eq_of_primary_dvd {z w : GaussianInt} (hz : Primary z) (hw : Primary w)
    (h : z ∣ w) (hn : z.norm = w.norm) (hne : z.norm ≠ 0) : w = z := by
  obtain ⟨u,rfl⟩ := h
  have hu := (primary_mul_iff hz u).mp hw
  rw [Zsqrtd.norm_mul] at hn
  have hnu : u.norm = 1 := by
    apply mul_left_cancel₀ hne
    simpa using hn.symm
  rw [norm_one_primary hnu hu, mul_one]

theorem prime_primary_pair {π z : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hn : π.norm=p) (hz : z.norm=p) (hπ : Primary π) (hpr : Primary z) :
    z = π ∨ z = star π := by
  have hne : π.norm ≠ 0 := by rw [hn]; exact_mod_cast hp.ne_zero
  have hprod : π ∣ z * star z := by
    rw [← Zsqrtd.norm_eq_mul_conj, show z.norm = π.norm from hz.trans hn.symm,
      Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  rcases (prime_of_norm hp hn).dvd_mul.mp hprod with h | h
  · exact Or.inl (eq_of_primary_dvd hπ hpr h (hn.trans hz.symm) hne)
  · have ee := eq_of_primary_dvd hπ ((primary_star_iff z).mpr hpr) h
      (by rw [Zsqrtd.norm_conj, hz, hn]) hne
    exact Or.inr (by rw [←ee,star_star])

theorem nonreal_of_norm {π : GaussianInt} {p : ℕ} (hp : p.Prime) (hn : π.norm=p) :
    π.im ≠ 0 := by
  intro h
  have he : p = π.re.natAbs * π.re.natAbs := by
    simpa only [GaussianInt.natAbs_norm_eq, h, Int.natAbs_zero, zero_mul, add_zero,
      Int.natAbs_natCast] using (congrArg Int.natAbs hn).symm
  have hu := hp.prime.irreducible.isUnit_or_isUnit he
  have hb : π.re.natAbs = 1 := by simpa using hu
  rw [hb] at he
  have := hp.one_lt
  omega

#print axioms prime_primary_pair
end BSDGaussianArithmetic

namespace BSDGaussianArithmetic
open BSDGaussianTheta Finset

def toGaussian : Lattice ≃ GaussianInt where
  toFun p := ⟨p.1,p.2⟩
  invFun z := (z.re,z.im)
  left_inv _ := rfl
  right_inv _ := rfl

theorem index_eq_norm (p : Lattice) : (normIndex p : ℤ) = (toGaussian p).norm := by
  rw [normIndex_cast,norm_eq]
  rfl

theorem primaryPart_eq (p : Lattice) : primaryPart p =
    if Primary (toGaussian p) then p.1 * chi5 (normIndex p) else 0 := by
  have a := residue_val p.1
  have b := residue_val p.2
  have hr (x : ℤ) : ((residue x).val:ℤ) ≡ x [ZMOD 5] := by
    rw [residue_val]
    change x%20%5=x%5
    omega
  have hnorm := ((hr p.1).pow 2).add ((hr p.2).pow 2)
  have he : ((residue p.1).val^2 + (residue p.2).val^2) % 5 = normIndex p % 5 := by
    apply (Int.natCast_modEq_iff).mp
    push_cast
    rw [normIndex_cast]
    exact hnorm
  have he' : chi5 ((residue p.1).val^2 + (residue p.2).val^2) = chi5 (normIndex p) := by
    unfold chi5
    rw [he]
  have hcond : ((residue p.1).val % 2 = 1 ∧ (residue p.2).val % 2 = 0 ∧
    ((residue p.1).val + (residue p.2).val) % 4 = 1) ↔ Primary (toGaussian p) := by
    change _ ↔ (p.1%2=1 ∧ p.2%2=0 ∧ (p.1+p.2)%4=1)
    omega
  simp only [primaryPart,primaryMask,he',hcond]
  split_ifs <;> simp

def generators (n : ℕ) : Finset GaussianInt :=
  ((normShell n).map toGaussian.toEmbedding).filter Primary

theorem mem_generators {n : ℕ} {z : GaussianInt} :
    z ∈ generators n ↔ z.norm = n ∧ Primary z := by
  simp only [generators, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,h⟩
    refine ⟨?_,h⟩
    change (toGaussian p).norm = n
    rw [←index_eq_norm, (mem_normShell p n).mp hp]
  · rintro ⟨hn,h⟩
    refine ⟨⟨toGaussian.symm z, (mem_normShell _ n).mpr ?_, toGaussian.apply_symm_apply z⟩,h⟩
    exact_mod_cast (index_eq_norm (toGaussian.symm z)).trans ((congrArg Zsqrtd.norm (toGaussian.apply_symm_apply z)).trans hn)

def generatorSum (n : ℕ) : GaussianInt := ∑ z ∈ generators n, z

theorem primaryCoeff_eq (n : ℕ) : primaryCoefficient n = chi5 n * (generatorSum n).re := by
  classical
  have eq : (generatorSum n).re = ∑ z ∈ generators n, z.re := by
    let h : GaussianInt →+ ℤ := ⟨⟨Zsqrtd.re, rfl⟩, fun _ _ => rfl⟩
    exact map_sum h _ _
  rw [eq, generators, Finset.sum_filter, Finset.sum_map, Finset.mul_sum]
  unfold primaryCoefficient
  apply sum_congr rfl
  intro p hp
  rw [primaryPart_eq, (mem_normShell p n).mp hp]
  change _ = chi5 n * (if Primary (toGaussian p) then p.1 else 0)
  split_ifs <;> ring

theorem generators_split {p : ℕ} {π : GaussianInt} (hp : p.Prime) (hn : π.norm=p) (hπ : Primary π) :
    generators p = {π,star π} := by
  ext z
  rw [mem_generators, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz,h⟩
    exact prime_primary_pair hp hn hz hπ h
  · rintro (rfl | rfl)
    · exact ⟨hn,hπ⟩
    · exact ⟨(Zsqrtd.norm_conj π).trans hn,(primary_star_iff π).mpr hπ⟩

theorem primary_split {p : ℕ} {π : GaussianInt} (hp : p.Prime) (hn : π.norm=p) (hπ : Primary π) :
    primaryCoefficient p = 2 * chi5 p * π.re := by
  have ne : π ≠ star π := by
    intro h
    have he := congrArg Zsqrtd.im h
    change π.im = -π.im at he
    exact nonreal_of_norm hp hn (by omega)
  rw [primaryCoeff_eq, generatorSum, generators_split hp hn hπ, Finset.sum_pair ne]
  change chi5 p * (π.re + π.re) = _
  ring

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem chi5_legendre (p : ℕ) : chi5 p = legendreSym 5 p := by
  rw [legendreSym.mod]
  rw [← Int.natCast_mod]
  have he : chi5 p = chi5 (p%5) := by simp [chi5]
  rw [he]
  have table : ∀ r : Fin 5, chi5 r.val = legendreSym 5 r.val := by decide
  exact table ⟨p%5, Nat.mod_lt _ (by decide)⟩

open BSDCMReduction BSDGaussianOdd Polynomial in
theorem standardFactor_split (p : ℕ) [hp : Fact p.Prime] (hg : ¬p ∣ 10) (hs : p%4=1) :
    standardFactor p = 1 - C (primaryCoefficient p) * X + C (p:ℤ)*X^2 := by
  let _ : (five (ZMod p)).IsElliptic := ⟨by
    rw [five_delta,isUnit_iff_ne_zero]
    exact pow_ne_zero _ (fun h => hg ((ZMod.natCast_eq_zero_iff 10 p).mp h))⟩
  have hd : (5:ZMod p) ≠ 0 := by
    intro h
    have h' : ((5:ℕ):ZMod p)=0 := by simpa using h
    have hp5 := (ZMod.natCast_eq_zero_iff 5 p).mp h'
    exact hg (hp5.trans (by decide))
  obtain ⟨π,hn,ha,hb,hpr,he⟩ := BSDGaussianJacobi.curve_trace (F := ZMod p)
    (by simpa only [ZMod.card] using hs) (five (ZMod p)) 5 hd rfl rfl rfl (by change (-25:ZMod p) = -5^2; ring) rfl
  rw [ZMod.card] at hn he
  have hχ : quadraticChar (ZMod p) 5 = chi5 p := by
    rw [chi5_legendre, ← legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p)
      (by decide) (by omega)]
    change quadraticChar (ZMod p) 5 = quadraticChar (ZMod p) ((5:ℤ):ZMod p)
    norm_num
  rw [hχ, ← primary_split hp.out ((norm_eq π).trans hn) ⟨ha,hb,hpr⟩] at he
  simp only [standardFactor, he]

#print axioms primaryCoeff_eq
#print axioms standardFactor_split
end BSDGaussianArithmetic

namespace BSDGaussianArithmetic
open Finset BSDGaussianTheta

def scaled (a : GaussianInt) (n : ℕ) := (generators n).image (fun z => a*z)

theorem sum_scaled {a : GaussianInt} (ha : a ≠ 0) (n : ℕ) :
    (∑ z ∈ scaled a n, z) = a * generatorSum n := by
  unfold scaled generatorSum
  rw [sum_image, Finset.mul_sum]
  intro x _ y _ h
  exact mul_left_cancel₀ ha h

theorem mem_scaled {a z : GaussianInt} {n : ℕ} (ha : Primary a) (ha₀ : a.norm ≠ 0) :
    z ∈ scaled a n ↔ z.norm = a.norm*n ∧ Primary z ∧ a ∣ z := by
  rw [scaled, Finset.mem_image]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨hn,hpr⟩ := mem_generators.mp hw
    exact ⟨by rw [Zsqrtd.norm_mul, hn],(primary_mul_iff ha _).mpr hpr,dvd_mul_right _ _⟩
  · rintro ⟨hn,hpr,w,rfl⟩
    refine ⟨w, mem_generators.mpr ⟨?_,(primary_mul_iff ha w).mp hpr⟩,rfl⟩
    rw [Zsqrtd.norm_mul] at hn
    exact mul_left_cancel₀ ha₀ hn

theorem star_dvd_star {a z : GaussianInt} (h : a ∣ star z) : star a ∣ z := by
  obtain ⟨w,hw⟩ := h
  exact ⟨star w,by rw [← star_star z,hw,star_mul,mul_comm]⟩

theorem divide_by_norm {p n : ℕ} {π z : GaussianInt} (hp : p.Prime) (hn : π.norm=p)
    (hz : z.norm=p*n) : π ∣ z ∨ star π ∣ z := by
  have h : π ∣ z*star z := by
    rw [←Zsqrtd.norm_eq_mul_conj, hz, Int.cast_mul,
      show ((p:ℤ):GaussianInt) = π*star π by rw [←Zsqrtd.norm_eq_mul_conj,hn]]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  exact ((prime_of_norm hp hn).dvd_mul.mp h).imp_right star_dvd_star

theorem split_union {p : ℕ} {π : GaussianInt} (hp : p.Prime) (hn : π.norm=p)
    (hpr : Primary π) (n : ℕ) :
    generators (p*n) = scaled π n ∪ scaled (star π) n := by
  have hne : π.norm ≠ 0 := by rw [hn]; exact_mod_cast hp.ne_zero
  ext z
  simp only [mem_generators,mem_union,mem_scaled hpr hne,
    mem_scaled ((primary_star_iff π).mpr hpr) (by simpa [Zsqrtd.norm_conj] using hne),
    Zsqrtd.norm_conj,hn,Nat.cast_mul]
  constructor
  · rintro ⟨hz,hzpr⟩
    exact (divide_by_norm hp hn hz).imp (fun h => ⟨hz,hzpr,h⟩) (fun h => ⟨hz,hzpr,h⟩)
  · rintro (⟨h,hp',_⟩ | ⟨h,hp',_⟩) <;> exact ⟨h,hp'⟩

theorem split_inter_dvd {p : ℕ} {π z : GaussianInt} (hp : p.Prime) (hn : π.norm=p)
    (hpr : Primary π) : π ∣ z ∧ star π ∣ z ↔ (p : GaussianInt) ∣ z := by
  have hnorm : (p : GaussianInt) = π*star π := by
    rw [←Zsqrtd.norm_eq_mul_conj,hn,Int.cast_natCast]
  rw [hnorm]
  constructor
  · rintro ⟨h₁,w,rfl⟩
    have hne : π.norm ≠ 0 := by rw [hn]; exact_mod_cast hp.ne_zero
    rcases (prime_of_norm hp hn).dvd_mul.mp h₁ with h | h
    · have he := eq_of_primary_dvd hpr ((primary_star_iff π).mpr hpr) h
          (Zsqrtd.norm_conj π).symm hne
      have e := congrArg Zsqrtd.im he
      change -π.im = π.im at e
      exact (nonreal_of_norm hp hn (by omega)).elim
    · obtain ⟨u,rfl⟩ := h
      exact ⟨u,by ring⟩
  · intro h
    exact ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩

theorem norm_cancel {z : GaussianInt} {p n : ℕ} (hp : p ≠ 0)
    (hd : (p:GaussianInt) ∣ z) (hn : z.norm = p*n) : p ∣ n := by
  obtain ⟨w,rfl⟩ := hd
  rw [Zsqrtd.norm_mul,Zsqrtd.norm_natCast] at hn
  have hc : (p:ℤ) * w.norm = n := by
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp)
    simpa only [mul_assoc] using hn
  have h' : (p:ℤ) ∣ (n:ℤ) := ⟨w.norm,hc.symm⟩
  exact_mod_cast h'

theorem split_inter {p : ℕ} {π : GaussianInt} (hp : p.Prime) (hn : π.norm=p)
    (hpr : Primary π) (n : ℕ) :
    scaled π n ∩ scaled (star π) n =
      if p ∣ n then scaled (p:GaussianInt) (n/p) else ∅ := by
  have hne : π.norm ≠ 0 := by rw [hn]; exact_mod_cast hp.ne_zero
  have hnorm : (p : GaussianInt) = π*star π := by rw [←Zsqrtd.norm_eq_mul_conj,hn,Int.cast_natCast]
  have hc : Primary (p:GaussianInt) := hnorm ▸ (primary_mul_iff hpr _).mpr ((primary_star_iff _).mpr hpr)
  ext z
  simp only [mem_inter,mem_scaled hpr hne,
    mem_scaled ((primary_star_iff π).mpr hpr) (by simpa [Zsqrtd.norm_conj] using hne),
    Zsqrtd.norm_conj, hn]
  by_cases h : p ∣ n
  · rw [if_pos h,mem_scaled hc (by rw [Zsqrtd.norm_natCast]; exact mul_ne_zero (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hp.ne_zero)),
      Zsqrtd.norm_natCast]
    have eq : (p:ℤ)*(p:ℤ)*((n/p:ℕ):ℤ) = (p:ℤ)*n := by
      rw [mul_assoc,←Nat.cast_mul,Nat.mul_div_cancel' h]
    rw [eq, ← split_inter_dvd hp hn hpr]
    tauto
  · rw [if_neg h]
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨⟨hz,_,ha⟩,⟨_,_,hb⟩⟩
    exact h (norm_cancel hp.ne_zero ((split_inter_dvd hp hn hpr).mp ⟨ha,hb⟩) hz)

theorem generator_split_recurrence {p : ℕ} {π : GaussianInt} (hp : p.Prime) (hn : π.norm=p)
    (hpr : Primary π) (n : ℕ) :
    generatorSum (p*n) = (π + star π) * generatorSum n -
      (if p ∣ n then (p:GaussianInt) * generatorSum (n/p) else 0) := by
  have hn₀ : π ≠ 0 := by intro h; rw [h, Zsqrtd.norm_zero] at hn; exact hp.ne_zero (by omega)
  have hs₀ : star π ≠ 0 := by simpa using hn₀
  have hh := Finset.sum_union_inter (s₁ := scaled π n) (s₂ := scaled (star π) n) (f := id)
  simp only [id_eq,←split_union hp hn hpr,split_inter hp hn hpr,sum_scaled hn₀,sum_scaled hs₀] at hh
  change (∑ z ∈ generators (p*n), z) = _ 
  split_ifs at hh ⊢ with hd
  · rw [sum_scaled (by exact_mod_cast hp.ne_zero)] at hh
    linear_combination (norm := ring_nf) hh
  · rw [Finset.sum_empty] at hh
    linear_combination (norm := ring_nf) hh

#print axioms generator_split_recurrence
end BSDGaussianArithmetic

namespace BSDGaussianArithmetic
open Finset BSDGaussianTheta

theorem chi5_mul (a b : ℕ) : chi5 (a*b) = chi5 a * chi5 b := by
  have table : ∀ x y : Fin 5, chi5 (x.val*y.val) = chi5 x.val*chi5 y.val := by decide
  have h := table ⟨a%5,Nat.mod_lt _ (by decide)⟩ ⟨b%5,Nat.mod_lt _ (by decide)⟩
  simpa only [chi5,Nat.mod_mod, ← Nat.mul_mod a b 5] using h

theorem chi5_sq {p : ℕ} (hp : ¬ 5 ∣ p) : chi5 p ^ 2 = 1 := by
  have h : p%5≠0 := fun h => hp (Nat.dvd_of_mod_eq_zero h)
  have b := Nat.mod_lt p (by decide : 0 < 5)
  unfold chi5
  generalize p%5 = r at *
  interval_cases r <;> norm_num at *

theorem chi5_succ {p n : ℕ} (h5 : ¬5 ∣ p) (hd : p ∣ n) :
    chi5 (p*n) = chi5 (n/p) := by
  have e := Nat.mul_div_cancel' hd
  have hh : chi5 n = chi5 p * chi5 (n/p) := by
    calc
      _ = chi5 (p*(n/p)) := congrArg chi5 e.symm
      _ = _ := chi5_mul _ _
  rw [chi5_mul,hh,←mul_assoc,←sq,chi5_sq h5, one_mul]

theorem real_sum_split {p : ℕ} {π : GaussianInt} (hp : p.Prime) (hn : π.norm=p)
    (hpr : Primary π) (n : ℕ) :
    (generatorSum (p*n)).re = (2 * π.re) * (generatorSum n).re -
      (if p ∣ n then (p:ℤ) * (generatorSum (n/p)).re else 0) := by
  rw [generator_split_recurrence hp hn hpr]
  split_ifs <;> simp only [Zsqrtd.re_sub, Zsqrtd.re_mul,Zsqrtd.re_add,Zsqrtd.im_add,
    Zsqrtd.re_star,Zsqrtd.im_star,Zsqrtd.re_natCast,Zsqrtd.im_natCast,Zsqrtd.re_zero] <;> ring

theorem coefficient_split_recurrence {p : ℕ} {π : GaussianInt} (hp : p.Prime) (h5 : ¬5 ∣ p)
    (hn : π.norm=p) (hpr : Primary π) (n : ℕ) :
    primaryCoefficient (p*n) = primaryCoefficient p * primaryCoefficient n -
      (if p ∣ n then (p:ℤ)* primaryCoefficient (n/p) else 0) := by
  rw [primaryCoeff_eq,real_sum_split hp hn hpr,primary_split hp hn hpr,primaryCoeff_eq n,
    primaryCoeff_eq (n/p),chi5_mul]
  split_ifs with hd
  · have he : chi5 p*chi5 n = chi5 (n/p) := by rw [←chi5_mul,chi5_succ h5 hd]
    linear_combination (norm := ring_nf) - ((p:ℤ)*(generatorSum (n/p)).re) * he
  · ring

theorem inert_divides {p n : ℕ} [Fact p.Prime] (hin : p%4=3) {z : GaussianInt}
    (hn : z.norm = p*n) : (p:GaussianInt) ∣ z := by
  have h : (p:GaussianInt) ∣ z*star z := by
    rw [← Zsqrtd.norm_eq_mul_conj,hn,Int.cast_mul,Int.cast_natCast]
    exact dvd_mul_right _ _
  rcases ((GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr hin).dvd_mul.mp h with h | h
  · exact h
  · simpa using star_dvd_star h

theorem inert_generators (p n : ℕ) [hp : Fact p.Prime] (hin : p%4=3) :
    generators (p*n) = if p ∣ n then scaled (-(p:GaussianInt)) (n/p) else ∅ := by
  have hpr : Primary (-(p:GaussianInt)) := by
    change (-(p:ℤ))%2=1 ∧ (-(0:ℤ))%2=0 ∧ (-(p:ℤ)+ -0)%4=1
    omega
  have hn : (-(p:GaussianInt)).norm = (p:ℤ)*p := by rw [Zsqrtd.norm_neg, Zsqrtd.norm_natCast]
  have hp₀ : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  ext z
  rw [mem_generators,Nat.cast_mul]
  split_ifs with hd
  · rw [mem_scaled hpr (hn ▸ mul_ne_zero hp₀ hp₀), hn, mul_assoc]
    have he : (p:ℤ)*((n/p:ℕ):ℤ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
    rw [he]
    constructor
    · rintro ⟨h,hp'⟩
      exact ⟨h,hp',neg_dvd.mpr (inert_divides hin h)⟩
    · exact fun h => ⟨h.1,h.2.1⟩
  · simp only [Finset.notMem_empty, iff_false]
    rintro ⟨h,_⟩
    exact hd (norm_cancel hp.out.ne_zero (inert_divides hin h) h)

theorem coefficient_inert_recurrence (p n : ℕ) [hp : Fact p.Prime] (hin : p%4=3) (h5 : ¬5 ∣ p) :
    primaryCoefficient (p*n) = -(if p ∣ n then (p:ℤ)*primaryCoefficient (n/p) else 0) := by
  rw [primaryCoeff_eq, generatorSum, inert_generators p n hin]
  split_ifs with hd
  · rw [sum_scaled (by exact neg_ne_zero.mpr (by exact_mod_cast hp.out.ne_zero)),
      chi5_succ h5 hd,primaryCoeff_eq]
    simp [Zsqrtd.re_mul]
    ring
  · simp

theorem coefficient_even (n : ℕ) : primaryCoefficient (2*n) = 0 := by
  have he : generators (2*n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hn,ha,hb,_⟩ := mem_generators.mp hz
    rw [norm_eq,Nat.cast_mul] at hn
    have ha' : z.re ≡ 1 [ZMOD 2] := ha
    have hb' : z.im ≡ 0 [ZMOD 2] := hb
    have hmod := ((ha'.pow 2).add (hb'.pow 2)).eq
    rw [hn] at hmod
    norm_num at hmod
  rw [primaryCoeff_eq,generatorSum,he]
  simp

theorem coefficient_five (n : ℕ) : primaryCoefficient (5*n) = 0 := by
  rw [primaryCoeff_eq, chi5_mul,show chi5 5 = 0 by decide,zero_mul,zero_mul]

end BSDGaussianArithmetic

namespace BSDGaussianArithmetic
open BSDGaussianTheta BSDCMReduction BSDGaussianOdd BSDGaussianEuler BSDRationalCoefficients

theorem split_data (p : ℕ) [Fact p.Prime] (hs : p%4=1) :
    ∃ π : GaussianInt, π.norm=p ∧ Primary π := by
  obtain ⟨π, hn, a,b,c,_⟩ := BSDGaussianJacobi.split_primary_trace (F := ZMod p)
    (by simpa [ZMod.card] using hs)
  exact ⟨π, (norm_eq π).trans (by simpa [ZMod.card] using hn), a,b,c⟩

theorem good_five {p : ℕ} [hp : Fact p.Prime] (hg : ¬p ∣ 10) : ¬5 ∣ p := by
  intro hd
  rcases (Nat.dvd_prime hp.out).mp hd with h | h
  · omega
  · exact hg (h ▸ (by decide : 5 ∣ 10))

theorem split_or_inert (p : ℕ) [hp : Fact p.Prime] (hg : ¬p ∣ 10) : p%4 = 1 ∨ p%4=3 := by
  have h₂ : p ≠ 2 := by rintro rfl; exact hg (by decide)
  have ho := (hp.out.mod_two_eq_one_iff_ne_two).mpr h₂
  omega

theorem inert_prime_zero {p : ℕ} [hp : Fact p.Prime] (hg : ¬p ∣ 10) (hin : p%4=3) :
    primaryCoefficient p = 0 := by
  have h := coefficient_inert_recurrence p 1 hin (good_five hg)
  simpa [hp.out.not_dvd_one] using h

theorem coefficient_recurrence (p n : ℕ) [hp : Fact p.Prime] (hg : ¬p ∣ 10) :
    primaryCoefficient (p*n) = primaryCoefficient p * primaryCoefficient n -
      (if p ∣ n then (p:ℤ)*primaryCoefficient (n/p) else 0) := by
  rcases split_or_inert p hg with h | h
  · obtain ⟨π,hn,ha⟩ := split_data p h
    exact coefficient_split_recurrence hp.out (good_five hg) hn ha n
  · rw [inert_prime_zero hg h,zero_mul,zero_sub]
    exact coefficient_inert_recurrence p n h (good_five hg)

open Polynomial in
theorem good_polynomial (p : ℕ) [hp : Fact p.Prime] (hg : ¬p ∣ 10) :
    standardFactor p = 1 - C (primaryCoefficient p)*X + C (p:ℤ)*X^2 := by
  rcases split_or_inert p hg with h | h
  · exact standardFactor_split p hg h
  · rw [standard_inert p hg h, inert_prime_zero hg h]
    simp

open PowerSeries ArithmeticFunction

noncomputable def goodSeries (p : ℕ) : PowerSeries ℤ :=
  invOfUnit (1 - C (primaryCoefficient p)*X + C (p:ℤ)*X^2) 1

theorem good_id (p : ℕ) :
    goodSeries p - (goodSeries p * C (primaryCoefficient p))*X +
       (goodSeries p * C (p:ℤ))*X^2 = 1 := by
  calc
    _ = goodSeries p * (1 - C (primaryCoefficient p)*X + C (p:ℤ)*X^2) := by ring
    _ = 1 := invOfUnit_mul _ 1 (by simp)

theorem good_zero (p : ℕ) : (goodSeries p).coeff 0 = 1 := by
  simp [goodSeries,coeff_zero_eq_constantCoeff,constantCoeff_invOfUnit]

theorem good_one (p : ℕ) : (goodSeries p).coeff 1 = primaryCoefficient p := by
  have h := congrArg (coeff (R:=ℤ) 1) (good_id p)
  simp [coeff_mul_X_pow',coeff_one] at h
  rw [← coeff_zero_eq_constantCoeff, good_zero, one_mul] at h
  linarith

theorem good_step (p k : ℕ) :
    (goodSeries p).coeff (k+2) = primaryCoefficient p * (goodSeries p).coeff (k+1) -
      (p:ℤ) * (goodSeries p).coeff k := by
  have h := congrArg (coeff (R:=ℤ) (k+2)) (good_id p)
  have hX := coeff_mul_X_pow (goodSeries p * C (primaryCoefficient p)) 1 (k+1)
  rw [pow_one] at hX
  simp only [map_add,map_sub,coeff_mul_X_pow,hX,coeff_mul_C,coeff_one,
    show k+2≠0 by omega, if_false] at h
  linear_combination (norm := ring_nf) h

theorem good_power (p k : ℕ) [hp : Fact p.Prime] (hg : ¬p ∣ 10) :
    (five ℚ).LFunction (p^k) = (goodSeries p).coeff k := by
  have h := prime_power (⟨p,hp.out⟩ : Nat.Primes) k
  change (five ℚ).LFunction (p^k) = rationalFactor p (p^k) at h
  rw [h,rationalFactor,if_neg hg,good_polynomial p hg,ofPowerSeries_apply_pow hp.out.one_lt]
  simp only [goodSeries, Polynomial.coe_sub,Polynomial.coe_add,Polynomial.coe_one,
    Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X]

theorem good_times_coprime (p m : ℕ) [hp : Fact p.Prime] (hg : ¬p ∣ 10) (hm : ¬p ∣ m) (k : ℕ) :
    primaryCoefficient (p^k*m) = (goodSeries p).coeff k * primaryCoefficient m := by
  induction k using Nat.twoStepInduction with
  | zero => simp [good_zero]
  | one => simpa [hm,good_one] using coefficient_recurrence p m hg
  | more k ih₀ ih₁ =>
    have eq : p^(k+2)*m = p*(p^(k+1)*m) := by ring
    have eq' : p^(k+1)*m = p*(p^k*m) := by ring
    have hd : p ∣ p^(k+1)*m := ⟨_,eq'⟩
    have hdiv : (p^(k+1)*m)/p = p^k*m := by rw [eq',Nat.mul_div_cancel_left _ hp.out.pos]
    rw [eq,coefficient_recurrence p _ hg,if_pos hd,hdiv,ih₀,ih₁,good_step]
    ring

theorem bad_times_coprime (p m k : ℕ) [hp : Fact p.Prime] (hb : p ∣ 10) (hk : k ≠ 0) :
    primaryCoefficient (p^k*m) = (five ℚ).LFunction (p^k) * primaryCoefficient m := by
  have ht := prime_power (⟨p,hp.out⟩ : Nat.Primes) k
  change (five ℚ).LFunction (p^k) = rationalFactor p (p^k) at ht
  rw [ht,rationalFactor,if_pos hb,one_apply_ne (ne_of_gt (one_lt_pow' hp.out.one_lt hk)), zero_mul]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [show p^(j+1)*m = p*(p^j*m) by ring]
  have hd : p ∣ 2*5 := hb
  rcases hp.out.dvd_mul.mp hd with h | h
  · have e := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h
    obtain rfl := e.resolve_left hp.out.ne_one
    exact coefficient_even _
  · have e := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h
    obtain rfl := e.resolve_left hp.out.ne_one
    exact coefficient_five _

/-- Every coefficient of the actual elliptic Dirichlet series is the explicit
finite primary Gaussian norm sum. -/
theorem all_coefficients (n : ℕ) : primaryCoefficient n = (five ℚ).LFunction n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 13
    · exact primary_initial n hsmall
    have hn : n ≠ 0 := by omega
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
    have hk : k ≠ 0 := by rintro rfl; simp at he; exact hm (he ▸ hd)
    have hm₀ : m ≠ 0 := by rintro rfl; simp_all
    have lt : m < n := by
      rw [he]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm₀) (one_lt_pow' hp.one_lt hk)
    have hcop := (hp.coprime_iff_not_dvd.mpr hm).pow_left k
    rw [he,global_mult.map_mul_of_coprime hcop,←ih m lt]
    by_cases hb : p ∣ 10
    · exact bad_times_coprime p m k hb hk
    · rw [good_power p k hb]
      exact good_times_coprime p m hb hm k

#print axioms all_coefficients
end BSDGaussianArithmetic

namespace BSDFive
open BSDGaussianTheta BSDGaussianArithmetic BSDCMReduction BSDCentralEstimate

/-- Signed inversion of the Fourier series defined from the elliptic Euler factors. -/
theorem elliptic_fricke : ∀ t : ℝ, 0 < t → fiveKernel (1/t) = -(t^2) * fiveKernel t :=
  fricke_of_primary_coefficients all_coefficients

noncomputable def rationalContinuation : ℂ → ℂ := rationalLift elliptic_fricke

theorem rational_entire : Differentiable ℂ rationalContinuation := rationalLift_entire _
theorem rational_agrees {s : ℂ} (hs : 3/2 < s.re) :
    rationalContinuation s = (five ℚ).LSeries s := rationalLift_agrees _ s hs

theorem rational_order (L : ℂ → ℂ)
    (hL : Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = (five ℚ).LSeries s) :
    meromorphicOrderAt L 1 = 1 := by
  have hm : Meromorphic rationalContinuation := fun s => (rational_entire.analyticAt s).meromorphicAt
  have h := BSDGaussianGlobal.germ_of_halfplane hL.1 hm
    (fun s hs => (hL.2 s hs).trans (rational_agrees hs).symm) 1
  exact (meromorphicOrderAt_congr h).trans (rational_simple_zero elliptic_fricke)

noncomputable def gaussianContinuation : ℂ → ℂ := rationalContinuation ^ 2

theorem gaussian_entire : Differentiable ℂ gaussianContinuation := rational_entire.pow 2

theorem gaussian_agrees (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    {s : ℂ} (hs : 3/2 < s.re) : gaussianContinuation s = (five K).LSeries s := by
  rw [BSDGaussianGlobal.square_on_halfplane K hs]
  change rationalContinuation s ^ 2 = _
  rw [rational_agrees hs]

theorem gaussian_order (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    (G : ℂ → ℂ) (hG : Meromorphic G ∧ ∀ s : ℂ, 3/2 < s.re → G s = (five K).LSeries s) :
    meromorphicOrderAt G 1 = 2 := gaussian_order_of_primary_coefficients K all_coefficients G hG

theorem base_curve_eq (K : Type*) [Field K] [NumberField K] :
    (ShortDyadic.curve (-25) 0).baseChange K = five K := by
  ext <;> simp [ShortDyadic.curve,WeierstrassCurve.baseChange,WeierstrassCurve.map,five]

theorem rational_weakBSD (L : ℂ → ℂ)
    (hL : Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = (five ℚ).LSeries s) :
    meromorphicOrderAt L 1 ≤ (Module.finrank ℤ (five ℚ).toAffine.Point : WithTop ℤ) := by
  rw [rational_order L hL,←base_curve_eq ℚ]
  exact_mod_cast ShortDyadic.rank_five ℚ

theorem gaussian_weakBSD (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    [IsCyclotomicExtension {4} ℚ K] (G : ℂ → ℂ)
    (hG : Meromorphic G ∧ ∀ s : ℂ, 3/2 < s.re → G s = (five K).LSeries s) :
    meromorphicOrderAt G 1 ≤ (Module.finrank ℤ (five K).toAffine.Point : WithTop ℤ) := by
  let _ : NeZero ((4:ℕ):ℚ) := ⟨by norm_num⟩
  let i := IsCyclotomicExtension.zeta 4 ℚ K
  have h := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have nei : i^2 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have sqi : (i^2)^2 = 1 := by rw [←pow_mul]; exact h.pow_eq_one
  have hi := (sq_eq_one_iff.mp sqi).resolve_left nei
  have lower := ShortDyadic.rank_five K
  have ev := BSDComplexMultiplication.even_rank_congruent 5 (by decide) K i hi
  obtain ⟨m,hm⟩ := ev
  rw [gaussian_order K G hG,←base_curve_eq K]
  change Module.finrank ℤ ((ShortDyadic.curve (-25) 0).baseChange K).Point = m+m at hm
  have h₂ : 2 ≤ Module.finrank ℤ ((ShortDyadic.curve (-25) 0).baseChange K).Point := by omega
  exact_mod_cast h₂

#print axioms elliptic_fricke
#print axioms rational_entire
#print axioms rational_agrees
#print axioms rational_order
#print axioms gaussian_entire
#print axioms gaussian_agrees
#print axioms gaussian_order
#print axioms rational_weakBSD
#print axioms gaussian_weakBSD
end BSDFive
