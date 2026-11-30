import GaussianQuadraticTwist
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.FieldTheory.KummerPolynomial

/-!
# Quadratic base change over every quadratic number field

For a nonsingular short integral model E: y² = x³ + Ax + B, an integer
d nonsquare over ℚ, and a quadratic number field K containing a square
root of d, the central orders of any three Hasse–Weil meromorphic
continuations satisfy ord₁ L(E/K) = ord₁ L(E/ℚ) + ord₁ L(Eᵈ/ℚ).
Here Eᵈ has coefficients d²A and d³B. Every quadratic number field
admits such an integral d, chosen independently of E. See
`BSDTwist.quadratic_order` and `BSDTwist.every_quadratic_field_order`.

For the order ℤ[√d] inside the ring of integers the explicit element
2d belongs to its conductor. Outside 2dΔ the Kummer–Dedekind
correspondence identifies splitting and inertia with the factorization
of X²−d over the prime field. Combining this with the local factor and
finite-exception comparison theorems from the preceding modules gives the
central-order equality without a hypothesis on Euler factors. The algebraic
rank splits unconditionally; the final transfer of the one-sided BSD bound
assumes the two rational bounds and the continuations.

The Kummer–Dedekind input is Xavier Roblot's Mathlib formalization.
The preceding project modules credit the Mordell–Weil, Hasse bound, and
L-series convergence inputs. The mathematical identity is the quadratic
case of Artin formalism. See Dokchitser, Evans and Wiersema, On a BSD-type
formula for L-values of Artin twists of elliptic curves (2021).

Replay against FormalConjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53
with the adjacent GaussianQuadraticTwist and its dependencies built.
-/

noncomputable section

/- Splitting types of quadratic integer generators, via Kummer–Dedekind. -/

namespace BSDTwist
open Polynomial UniqueFactorizationMonoid NumberField RingOfIntegers
open scoped Classical

theorem quad_irred {F : Type*} [Field F] (d : F) (h : ¬IsSquare d) :
    Irreducible (X^2 - C d) := by
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro b he
  exact h ⟨b,by rw [←he,pow_two]⟩

theorem quad_factors_inert (p : ℕ) [Fact p.Prime] (d : ZMod p) (h : ¬IsSquare d) :
    (normalizedFactors (X^2 - C d)).toFinset = {X^2 - C d} := by
  rw [normalizedFactors_irreducible (quad_irred d h),
    (monic_X_pow_sub_C d (by decide : 2 ≠ 0)).normalize_eq_self]
  simp

theorem quad_factors_split (p : ℕ) [Fact p.Prime] (r : ZMod p) :
    (normalizedFactors (X^2 - C (r*r))).toFinset = {X-C r,X-C (-r)} := by
  let a : (ZMod p)[X] := X-C r
  let b : (ZMod p)[X] := X-C (-r)
  have h : X^2 - C (r*r) = a*b := by simp only [a,b,map_neg,map_mul]; ring
  rw [h,normalizedFactors_mul (irreducible_X_sub_C r).ne_zero (irreducible_X_sub_C (-r)).ne_zero,
    normalizedFactors_irreducible (irreducible_X_sub_C r),normalizedFactors_irreducible (irreducible_X_sub_C (-r)),
    (monic_X_sub_C r).normalize_eq_self, (monic_X_sub_C (-r)).normalize_eq_self]
  simp

variable {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 600000 in
theorem quadratic_splitting (θ : 𝓞 K) (d : ℤ) (poly : minpoly ℤ θ = X^2-C d)
    (p : ℕ) [hp : Fact p.Prime] (index : ¬ p ∣ exponent θ) (odd : p ≠ 2) (hd : (d:ZMod p) ≠ 0) :
    let split := IsSquare (d : ZMod p)
    let places := Ideal.primesOver (Ideal.span {(p:ℤ)}) (𝓞 K)
    places.ncard = (if split then 2 else 1) ∧
      ∀ v ∈ places, Ideal.inertiaDeg v ℤ = if split then 1 else 2 := by
  classical
  let Q : (ZMod p)[X] := X^2-C (d : ZMod p)
  let factors := monicFactorsMod θ p
  let places := Ideal.primesOver (Ideal.span {(p:ℤ)}) (𝓞 K)
  let e : places ≃ factors := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod index
  have fac : factors = (normalizedFactors Q).toFinset := by
    simp [factors,poly,Q]
  have count : places.ncard = factors.card := by
    rw [←Nat.card_coe_set_eq,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  have deg (v : places) : Ideal.inertiaDeg v.val ℤ = (e v).val.natDegree := by
    have h := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' index (e v).prop
    change Ideal.inertiaDeg (e.symm (e v)).val ℤ = _ at h
    rwa [e.symm_apply_apply] at h
  change places.ncard = _ ∧ ∀ v ∈ places, _ = _
  by_cases s : IsSquare (d : ZMod p)
  · rcases s with ⟨r,hr⟩
    have hs : IsSquare (d:ZMod p) := ⟨r,hr⟩
    simp only [if_pos hs]
    have both : factors = {X-C r,X-C (-r)} := by rw [fac]; change (normalizedFactors (X^2-C (d:ZMod p))).toFinset = _; rw [hr]; exact quad_factors_split p r
    have nr : X-C r ≠ X-C (-r) := by
      intro h
      have v := congrArg (fun P : (ZMod p)[X] => P.eval r) h
      simp at v
      have h2 : (2 : ZMod p) ≠ 0 := by
        intro hz
        exact ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hz)).elim hp.out.ne_one odd
      have zero : (2:ZMod p)*r = 0 := by linear_combination -v
      exact hd (by rw [hr,(mul_eq_zero.mp zero).resolve_left h2,zero_mul])
    constructor
    · rw [count,both,Finset.card_pair nr]
    · intro v hv
      let V : places := ⟨v,hv⟩
      have classify (x : (ZMod p)[X]) (hx : x ∈ factors) : x = X-C r ∨ x = X-C (-r) := by
        rwa [both,Finset.mem_insert,Finset.mem_singleton] at hx
      have mem := classify _ (e V).prop
      change Ideal.inertiaDeg V.val ℤ = 1
      rcases mem with he|he <;> rw [deg,he,natDegree_X_sub_C]
  · simp only [if_neg s]
    have only : factors = {Q} := by rw [fac]; exact quad_factors_inert p (d : ZMod p) s
    constructor
    · rw [count,only,Finset.card_singleton]
    · intro v hv
      let V : places := ⟨v,hv⟩
      have classify (x : (ZMod p)[X]) (hx : x ∈ factors) : x = Q := by rwa [only,Finset.mem_singleton] at hx
      have mem := classify _ (e V).prop
      change Ideal.inertiaDeg V.val ℤ = 2
      rw [deg,mem]
      exact natDegree_X_pow_sub_C

end BSDTwist

/- An explicit conductor bound for a quadratic integer generator. -/

namespace BSDTwist
open NumberField RingOfIntegers Polynomial
variable {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem quadratic_conductor (θ : 𝓞 K) (d : ℤ) (hn : ¬IsSquare (d:ℚ))
    (hs : (θ:K)^2 = (d:K)) : ((2*d:ℤ):𝓞 K) ∈ conductor ℤ θ := by
  obtain ⟨τ,_,hi,fix⟩ := quadratic_conjugation (K := ℚ) (D := K)
  have neg : τ (θ:K) = -(θ:K) := by
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp (show (τ (θ:K))^2 = (θ:K)^2 by rw [←map_pow,hs,map_intCast])).resolve_left
    intro h
    obtain ⟨a,ha⟩ := (fix _).mp h
    apply hn
    exact ⟨a,(algebraMap ℚ K).injective (by rw [map_mul,ha,←pow_two,hs,map_intCast])⟩
  have fixed_integer (z : K) (hz : IsIntegral ℤ z) (hf : τ z = z) : ∃ a : ℤ, (a:K) = z := by
    obtain ⟨b,hb⟩ := (fix z).mp hf
    have hb' : IsIntegral ℤ b := (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp (hb ▸ hz)
    obtain ⟨a,ha⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hb'
    exact ⟨a, by rw [←hb,←ha]; simp⟩
  rw [mem_conductor_iff]
  intro y
  let z : K := y
  have hy : IsIntegral ℤ z := y.isIntegral_coe
  have ht : IsIntegral ℤ (τ z) := map_isIntegral_int τ.toRingHom hy
  obtain ⟨a,ha⟩ := fixed_integer (z+τ z) (hy.add ht) (by rw [map_add,hi]; abel)
  obtain ⟨b,hb⟩ := fixed_integer ((θ:K)*(z-τ z)) (θ.isIntegral_coe.mul (hy.sub ht))
    (by rw [map_mul,neg,map_sub,hi]; ring)
  let S := Algebra.adjoin ℤ ({θ} : Set (𝓞 K))
  have eq : ((2*d:ℤ):𝓞 K)*y = (d:𝓞 K)*(a:𝓞 K)+θ*(b:𝓞 K) := by
    apply RingOfIntegers.coe_injective
    change ((↑(2*d:ℤ):K) * z) = (d:K)*(a:K) + (θ:K)*(b:K)
    rw [Int.cast_mul,Int.cast_ofNat,ha,hb,←hs]
    ring
  rw [eq]
  exact S.add_mem (S.mul_mem (S.algebraMap_mem d) (S.algebraMap_mem a))
    (S.mul_mem (Algebra.subset_adjoin (Set.mem_singleton θ)) (S.algebraMap_mem b))

theorem quadratic_exponent_dvd (θ : 𝓞 K) (d : ℤ) (hn : ¬IsSquare (d:ℚ))
    (hs : (θ:K)^2 = (d:K)) : exponent θ ∣ (2*d).natAbs := by
  let I := Ideal.under ℤ (conductor ℤ θ)
  have hm : (2*d) ∈ I := quadratic_conductor θ d hn hs
  rw [←Int.ideal_span_absNorm_eq_self I,Ideal.mem_span_singleton] at hm
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hm)

end BSDTwist

/- Existence of integral square-root generators in every quadratic number field. -/

namespace BSDTwist
open NumberField RingOfIntegers Polynomial

theorem exists_quadratic_integer (K : Type*) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] :
    ∃ (d : ℤ) (θ : 𝓞 K), ¬IsSquare (d:ℚ) ∧ (θ:K)^2 = (d:K) := by
  classical
  obtain ⟨τ,hne,hi,fix⟩ := quadratic_conjugation (K := ℚ) (D := K)
  have moved : ∃ y : 𝓞 K, τ (y:K) ≠ y := by
    by_contra! all
    apply hne
    ext z
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
    change τ ((a:K)/(b:K)) = (a:K)/(b:K)
    rw [map_div₀,all,all]
  obtain ⟨y,hy⟩ := moved
  let r : K := (y:K) - τ (y:K)
  have nonzero : r ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have neg : τ r = -r := by change τ ((y:K)-τ (y:K)) = -((y:K)-τ (y:K)); rw [map_sub,hi]; abel
  have integral : IsIntegral ℤ r := y.isIntegral_coe.sub (map_isIntegral_int τ.toRingHom y.isIntegral_coe)
  obtain ⟨q,hq⟩ := (fix (r^2)).mp (by rw [map_pow,neg,neg_sq])
  have iq : IsIntegral ℤ q := (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp (hq ▸ integral.pow 2)
  obtain ⟨d,hd⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral iq
  have sq : r^2 = (d:K) := by rw [←hq,←hd]; simp
  refine ⟨d,⟨r,integral⟩,?_,sq⟩
  rintro ⟨x,hx⟩
  have ex := congrArg (algebraMap ℚ K) hx
  have hpow : r^2 = (algebraMap ℚ K x)^2 := by simpa only [map_intCast,map_mul,←pow_two,map_pow,←sq] using ex
  have fr : τ r = r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpow with e|e
    · rw [e,τ.commutes]
    · rw [e,map_neg,τ.commutes]
  apply nonzero
  linear_combination (1/2:K) * (fr.symm.trans neg)

end BSDTwist

/- Quadratic base change over the rationals, away from the discriminant and the twist. -/

namespace BSDTwist
open WeierstrassCurve Polynomial IsDedekindDomain NumberField RingOfIntegers BSDPlaceFibers BSDEulerAssembly HasseWeil

variable {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

omit [Algebra.IsQuadraticExtension ℚ K] in
theorem quadratic_integer_minpoly (θ : 𝓞 K) (d : ℤ) (hn : ¬IsSquare (d:ℚ))
    (hs : (θ:K)^2 = (d:K)) : minpoly ℤ θ = X^2 - C d := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (Int.cast_injective)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral]
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
  symm
  apply minpoly.eq_of_irreducible_of_monic (quad_irred (d : ℚ) hn) _ (monic_X_pow_sub_C _ (by decide))
  change aeval (θ : K) (X^2 - C (d:ℚ)) = 0
  simp [hs]

theorem std_square_twist (A B d : ℤ) (p : ℕ) [hp : Fact p.Prime]
    (good : ¬(p:ℤ) ∣ (integralShort A B).Δ) (odd : p ≠ 2) (hd : (d : ZMod p) ≠ 0)
    (s : IsSquare (d : ZMod p)) :
    standardEuler (integralShort (d^2*A) (d^3*B)) p = standardEuler (integralShort A B) p := by
  classical
  let _ : (model (A:ZMod p) (B:ZMod p)).IsElliptic := by
    rw [←intShort_model]
    constructor
    rw [intModel,map_Δ,isUnit_iff_ne_zero]
    exact fun h => good ((CharP.intCast_eq_zero_iff (ZMod p) p _).mp h)
  have ht := twist_trace (d : ZMod p) (A : ZMod p) (B : ZMod p) hd (by rwa [ringChar.eq (ZMod p) p])
  rw [(quadraticChar_one_iff_isSquare hd).mpr s,one_mul] at ht
  have tw : intModel (integralShort (d^2*A) (d^3*B)) (ZMod p) = twist (d:ZMod p) (A:ZMod p) (B:ZMod p) := by
    simp [intShort_model,twist]
  simp only [standardEuler,primePoly,tw,intShort_model,goodPoly,ht]

theorem quadratic_block (θ : 𝓞 K) (A B d : ℤ) (hn : ¬IsSquare (d:ℚ)) (hs : (θ:K)^2 = (d:K))
    (I : HeightOneSpectrum ℤ) (p : ℕ) [hp : Fact p.Prime] (hid : I.asIdeal=Ideal.span {(p:ℤ)})
    (good : ¬(p:ℤ) ∣ (integralShort A B).Δ) (odd : ¬p ∣ (2*d).natAbs) :
    primeFactor (intModel (integralShort A B) K) I = primeFactor (intModel (integralShort A B) ℚ) I *
      primeFactor (intModel (integralShort (d^2*A) (d^3*B)) ℚ) I := by
  classical
  let E := integralShort A B
  let T := integralShort (d^2*A) (d^3*B)
  have dnd : ¬(p:ℤ) ∣ d := by
    intro h
    exact odd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (dvd_mul_of_dvd_right h 2)))
  have hd : (d : ZMod p) ≠ 0 := fun h => dnd ((CharP.intCast_eq_zero_iff _ p _).mp h)
  have p2 : p ≠ 2 := by
    intro h
    exact odd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (dvd_mul_of_dvd_left (by simp [h]) d)))
  have dt : T.Δ = d^6*E.Δ := by simp [E,T,integralShort,Δ,b₂,b₄,b₆,b₈]; ring
  have goodT : ¬(p:ℤ) ∣ T.Δ := by
    rw [dt]
    have prime := Nat.prime_iff_prime_int.mp hp.out
    intro h
    exact (prime.dvd_mul.mp h).elim (fun h' => dnd (prime.dvd_of_dvd_pow h')) good
  rw [rationalBlock _ I p hid good,rationalBlock _ I p hid goodT]
  have index : ¬p ∣ exponent θ := fun h => odd (h.trans (quadratic_exponent_dvd θ d hn hs))
  obtain ⟨count,deg⟩ := quadratic_splitting θ d (quadratic_integer_minpoly θ d hn hs) p index p2 hd
  have cnt : (above K I).card = if IsSquare (d:ZMod p) then 2 else 1 := by rw [card_above,hid]; exact count
  have member (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ above K I) :
      v.asIdeal.LiesOver (Ideal.span {(p:ℤ)}) :=
    ⟨((congrArg HeightOneSpectrum.asIdeal ((mem_above K I v).mp hv)).trans hid).symm⟩
  by_cases spl : IsSquare (d:ZMod p)
  · rw [if_pos spl] at cnt
    rw [std_square_twist A B d p good p2 hd spl]
    unfold primeFactor
    calc
      _ = ∏ _v ∈ above K I, standardEuler E p := by
        apply Finset.prod_congr rfl
        intro v hv
        let _ := member v hv
        exact intModel_degree_one E v p good (by simpa only [if_pos spl] using deg v.asIdeal ⟨v.isPrime,member v hv⟩)
      _ = _ := by rw [Finset.prod_const,cnt,pow_two]
  · rw [if_neg spl] at cnt
    unfold primeFactor
    calc
      _ = ∏ _v ∈ above K I, (standardEuler E p * standardEuler T p) := by
        apply Finset.prod_congr rfl
        intro v hv
        let _ := member v hv
        exact intShort_degree_two A B d v p good p2 spl (by simpa only [if_neg spl] using deg v.asIdeal ⟨v.isPrime,member v hv⟩)
      _ = _ := by rw [Finset.prod_const,cnt,pow_one]

end BSDTwist

/- Central order and rank transfer for integral short models over every quadratic number field. -/

namespace BSDTwist
open WeierstrassCurve Polynomial IsDedekindDomain NumberField RingOfIntegers HasseWeil

private theorem span_of_generator (I : HeightOneSpectrum ℤ) :
    I.asIdeal = Ideal.span {(Rat.HeightOneSpectrum.natGenerator I : ℤ)} := by
  have h := Rat.HeightOneSpectrum.span_natGenerator I
  change Ideal.span {(Rat.HeightOneSpectrum.natGenerator I : ℤ)} =
    I.asIdeal.map (Rat.IsIntegralClosure.intEquiv ℤ).toRingHom at h
  rw [show (Rat.IsIntegralClosure.intEquiv ℤ).toRingHom = RingHom.id ℤ from Subsingleton.elim _ _,Ideal.map_id] at h
  exact h.symm

private theorem generator_mono : Function.Injective (Rat.HeightOneSpectrum.natGenerator (R := ℤ)) := by
  intro I J eq
  apply HeightOneSpectrum.ext
  rw [span_of_generator I,span_of_generator J,eq]

variable {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem quadratic_order (A B d : ℤ) (smooth : (integralShort A B).Δ ≠ 0)
    (hn : ¬IsSquare (d:ℚ)) (r : K) (sq : r^2 = (d:K)) {L F G : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (intModel (integralShort A B) K) L)
    (hF : HasMeromorphicContinuation (intModel (integralShort A B) ℚ) F)
    (hG : HasMeromorphicContinuation (intModel (integralShort (d^2*A) (d^3*B)) ℚ) G) :
    meromorphicOrderAt L 1 = meromorphicOrderAt F 1 + meromorphicOrderAt G 1 := by
  classical
  have inte : IsIntegral ℤ r := ⟨X^2-C d,monic_X_pow_sub_C _ (by decide),by
    change aeval r (X^2-C d) = 0
    simp only [map_sub,map_pow,aeval_X,aeval_C,sq,algebraMap_int_eq]
    exact sub_self _⟩
  let θ : 𝓞 K := ⟨r,inte⟩
  let n := (2*d).natAbs * (integralShort A B).Δ.natAbs
  let S := n.divisors.preimage (Rat.HeightOneSpectrum.natGenerator (R := ℤ)) generator_mono.injOn
  have d0 : d ≠ 0 := by intro hd; exact hn (by simp [hd])
  have nz : n ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.mpr (mul_ne_zero (by decide) d0)) (Int.natAbs_ne_zero.mpr smooth)
  apply order_of_almost_all_factors _ _ _ S _ hL hF hG
  intro I hi
  let p := Rat.HeightOneSpectrum.natGenerator I
  let _ : Fact p.Prime := ⟨Rat.HeightOneSpectrum.prime_natGenerator I⟩
  have hp : ¬p ∣ n := fun h => hi (Finset.mem_preimage.mpr (Nat.mem_divisors.mpr ⟨h,nz⟩))
  apply quadratic_block θ A B d hn sq I p (span_of_generator I)
  · exact fun h => hp (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)) _)
  · exact fun h => hp (dvd_mul_of_dvd_left h _)

theorem quadratic_rank [DecidableEq K] (A B d : ℤ) (smooth : (integralShort A B).Δ ≠ 0)
    (hn : ¬IsSquare (d:ℚ)) (r : K) (sq : r^2 = (d:K)) :
    Module.finrank ℤ (intModel (integralShort A B) K).toAffine.Point =
      Module.finrank ℤ (intModel (integralShort A B) ℚ).toAffine.Point +
      Module.finrank ℤ (intModel (integralShort (d^2*A) (d^3*B)) ℚ).toAffine.Point := by
  let _ : (model (A:ℚ) (B:ℚ)).IsElliptic := by
    rw [←intShort_model]
    constructor
    rw [intModel,map_Δ,isUnit_iff_ne_zero]
    change ((integralShort A B).Δ : ℚ) ≠ 0
    exact_mod_cast smooth
  have E : (model (A:ℚ) (B:ℚ)).baseChange K = intModel (integralShort A B) K := by
    rw [model_map,intShort_model]; simp
  have T : twist (d:ℚ) (A:ℚ) (B:ℚ) = intModel (integralShort (d^2*A) (d^3*B)) ℚ := by
    simp [intShort_model,twist]
  rw [←E,rank_sqrt _ _ (d:ℚ) hn r (by simpa using sq),intShort_model A B ℚ,T]

theorem quadratic_rank_order_transfer [DecidableEq K] (A B d : ℤ) (smooth : (integralShort A B).Δ ≠ 0)
    (hn : ¬IsSquare (d:ℚ)) (r : K) (sq : r^2 = (d:K)) {L F G : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (intModel (integralShort A B) K) L)
    (hF : HasMeromorphicContinuation (intModel (integralShort A B) ℚ) F)
    (hG : HasMeromorphicContinuation (intModel (integralShort (d^2*A) (d^3*B)) ℚ) G)
    (hp : (Module.finrank ℤ (intModel (integralShort A B) ℚ).toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt F 1)
    (hm : (Module.finrank ℤ (intModel (integralShort (d^2*A) (d^3*B)) ℚ).toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt G 1) :
    (Module.finrank ℤ (intModel (integralShort A B) K).toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1 := by
  rw [quadratic_order A B d smooth hn r sq hL hF hG, quadratic_rank A B d smooth hn r sq,Nat.cast_add]
  exact add_le_add hp hm

theorem every_quadratic_field_order (K : Type*) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] :
    ∃ d : ℤ, ¬IsSquare (d:ℚ) ∧ ∃ r : K, r^2 = (d:K) ∧
      ∀ (A B : ℤ), (integralShort A B).Δ ≠ 0 → ∀ L F G : ℂ → ℂ,
      HasMeromorphicContinuation (intModel (integralShort A B) K) L →
      HasMeromorphicContinuation (intModel (integralShort A B) ℚ) F →
      HasMeromorphicContinuation (intModel (integralShort (d^2*A) (d^3*B)) ℚ) G →
      meromorphicOrderAt L 1 = meromorphicOrderAt F 1 + meromorphicOrderAt G 1 := by
  obtain ⟨d,θ,hn,hs⟩ := exists_quadratic_integer K
  exact ⟨d,hn,(θ:K),hs,fun A B h _ _ _ => quadratic_order A B d h hn (θ:K) hs⟩

end BSDTwist

#print axioms BSDTwist.quadratic_splitting

#print axioms BSDTwist.quadratic_exponent_dvd

#print axioms BSDTwist.exists_quadratic_integer

#print axioms BSDTwist.quadratic_block

#print axioms BSDTwist.quadratic_order

#print axioms BSDTwist.quadratic_rank

#print axioms BSDTwist.quadratic_rank_order_transfer

#print axioms BSDTwist.every_quadratic_field_order
