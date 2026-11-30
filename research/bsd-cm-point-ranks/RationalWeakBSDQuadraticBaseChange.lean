import QuadraticNumberFieldTwist
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import FormalConjectures.Millennium.BSD

/-!
# Weak BSD under quadratic base change of rational elliptic curves

For every elliptic curve W over ℚ and every quadratic number field K, the
rational weak BSD conjecture implies the full weak BSD statement for W over K.
The conclusion includes the existence of the meromorphic continuation and the
equality of its central order with the Mordell–Weil rank. No continuation over
the extension is assumed. The terminal theorem is
`BSDTwist.weakBSD_quadratic_base_change`. The finer
`BSDTwist.rational_pair_weakBSD` requires only the two rational instances for
W and its quadratic twist, and `BSDTwist.all_rational_curves_quadratic_transfer`
specifies the twist and the choice of a single generator for the field.

The proof clears denominators after a rational change to short Weierstrass
form. At the primes of good reduction of the integral model, every equation
in its isomorphism class has the same local factor. Using the adjacent
QuadraticNumberFieldTwist module, the products of good factors agree outside
a finite set. Entire correction polynomials at the excluded places are units
near the central point. Their quotient constructs a meromorphic continuation;
the proof assigns the original series values on the right half-plane and
checks agreement on punctured neighborhoods at any isolated denominator zeros.

The local minimal-model comparison extends the argument in the neighboring
BSDGaussianReduction module. The normalization uses Mathlib's elliptic curve
normal forms. The Kummer–Dedekind, number-field convergence, Hasse, and
Mordell–Weil dependencies are credited in the preceding modules. No rational
BSD instance is asserted. This is a formalization of a quadratic consequence
of Artin formalism, not a proof of the open conjecture.
Replay using pinned FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53
with the adjacent research modules and FormalConjectures.Millennium.BSD built.
-/

noncomputable section

/- Good local Euler factors for an arbitrary equation isomorphic to a smooth
integral model. Extends the minimal-fiber argument of BSDGaussianReduction. -/

namespace BSDTwist
open WeierstrassCurve IsLocalRing Polynomial IsDedekindDomain.HeightOneSpectrum
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]

theorem minimal_fiber_of_change (E : WeierstrassCurve R) [E.IsElliptic] (D : VariableChange K) :
    let V := (D • E.map (algebraMap R K)).minimal R
    V.HasGoodReduction R ∧ ∃ L : VariableChange (ResidueField R),
      L • E.map (residue R) = V.reduction R := by
  classical
  let φ := algebraMap R K
  let W := E.map φ
  let C := ((D • W).exists_isMinimal R).choose * D
  let V := (D • W).minimal R
  let M := integralModel R V
  let p := IsDiscreteValuationRing.maximalIdeal R
  have intW : WeierstrassCurve.IsIntegral R W := ⟨⟨E,rfl⟩⟩
  let _ := intW
  have maxW : p.valuation K W.Δ = 1 := by
    change p.valuation K (E.map φ).Δ = 1
    rw [map_Δ]
    apply (valuation_eq_one_iff_notMem (K:=K) (v:=p)).mpr
    change E.Δ ∉ IsLocalRing.maximalIdeal R
    simpa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] using E.isUnit_Δ
  have eqV : V = C • W := (mul_smul _ _ _).symm
  have back : C⁻¹ • V = W := by rw [eqV,inv_smul_smul]
  have ints : WeierstrassCurve.IsIntegral R (C⁻¹ • V) := back.symm ▸ intW
  have comp := (IsMinimal.val_Δ_maximal (R:=R) (W:=V)).2 ints
  dsimp only at comp
  rw [back,one_smul] at comp
  have aw : (valuation_Δ_aux R W).val=1 := (valuation_Δ_aux_eq_of_isIntegral R W).trans maxW
  have le : valuation_Δ_aux R V ≤ valuation_Δ_aux R W := by
    change (valuation_Δ_aux R V).val ≤ (valuation_Δ_aux R W).val
    rw [aw]; exact (valuation_Δ_aux R V).property
  have maxV : p.valuation K V.Δ = 1 := by
    rw [← valuation_Δ_aux_eq_of_isIntegral R V,le_antisymm le (comp le),aw]
  have good : V.HasGoodReduction R := { goodReduction := maxV }
  have um : IsUnit M.Δ := by
    have valM : p.valuation K (φ M.Δ)=1 := by rw [integralModel_Δ_eq]; exact maxV
    have non := (valuation_eq_one_iff_notMem (K:=K) (v:=p)).mp valM
    change M.Δ ∉ IsLocalRing.maximalIdeal R at non
    simpa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] using non
  let _ : M.IsElliptic := ⟨um⟩
  have change_eq : M.map φ = C • E.map φ := (baseChange_integralModel_eq R V).trans eqV
  obtain ⟨T,_,hD⟩ := BSDIntegralChange.descend_smooth_change E M C change_eq
  refine ⟨good,T.map (residue R),?_⟩
  rw [map_variableChange,hD]
  rfl


theorem good_euler_of_change (E : WeierstrassCurve R) [E.IsElliptic] (D : VariableChange K) :
    (D • E.map (algebraMap R K)).localEulerFactor R = (E.map (algebraMap R K)).localEulerFactor R := by
  classical
  let W := D • E.map (algebraMap R K)
  obtain ⟨good,L,hL⟩ := minimal_fiber_of_change E D
  have pts : Nat.card ((W.minimal R).reduction R).toAffine.Point = Nat.card (E.map (residue R)).toAffine.Point := by
    rw [←hL]
    exact BSDGoodModel.card_change _ L
  have hp : W.localPolynomial R = (E.map (algebraMap R K)).localPolynomial R := by
    rw [BSDIntegralChange.polynomial_of_integral]
    unfold localPolynomial
    rw [if_pos good,pts]
  change W.localEulerFactor R = _
  unfold localEulerFactor localPowerSeries
  rw [hp]

end BSDTwist

/- Integral short models for arbitrary rational Weierstrass curves. -/

namespace BSDTwist
open WeierstrassCurve

theorem rational_integral_short (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (A B : ℤ) (C : VariableChange ℚ), (integralShort A B).Δ ≠ 0 ∧ W = C • intModel (integralShort A B) ℚ := by
  classical
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let _ : Invertible (3 : ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨T,ht⟩ := W.exists_variableChange_isShortNF
  let V := T • W
  let a := V.a₄
  let b := V.a₆
  have hv : V = model a b := by
    ext
    · exact ht.a₁
    · exact ht.a₂
    · exact ht.a₃
    · rfl
    · rfl
  let m : ℤ := (a.den : ℤ)*b.den
  let A : ℤ := a.num*b.den*m^3
  let B : ℤ := b.num*a.den*m^5
  have den (x : ℚ) : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have num (x : ℚ) : (x.num : ℚ) = x*x.den := (div_eq_iff (den x)).mp x.num_div_den
  have nz : (m : ℚ) ≠ 0 := by simp only [m,Int.cast_mul,Int.cast_natCast]; exact mul_ne_zero (den a) (den b)
  have ha : (A:ℚ) = (m:ℚ)^4*a := by simp only [A,m,Int.cast_mul,Int.cast_natCast,Int.cast_pow,num]; ring
  have hb : (B:ℚ) = (m:ℚ)^6*b := by simp only [B,m,Int.cast_mul,Int.cast_natCast,Int.cast_pow,num]; ring
  let D : VariableChange ℚ := ⟨Units.mk0 (m:ℚ) nz,0,0,0⟩
  have hD : D • intModel (integralShort A B) ℚ = model a b := by
    rw [intShort_model]
    ext <;> simp [D,model,variableChange_def,ha,hb]
    all_goals field_simp
  have eq : W = (T⁻¹*D) • intModel (integralShort A B) ℚ := by
    rw [mul_smul,hD,←hv]; exact (inv_smul_smul T W).symm
  refine ⟨A,B,T⁻¹*D,?_,eq⟩
  intro h
  have n := W.isUnit_Δ.ne_zero
  rw [eq,variableChange_Δ,intModel,map_Δ,h,map_zero,mul_zero] at n
  exact n rfl

end BSDTwist

/- Prime blocks and Mordell–Weil groups of rational equations in the same change-of-variables orbit. -/

namespace BSDTwist
open WeierstrassCurve IsLocalRing NumberField IsDedekindDomain BSDPlaceFibers BSDEulerAssembly HasseWeil

variable {N : Type*} [Field N] [NumberField N]

theorem orbit_prime_block (E : WeierstrassCurve ℤ) (W : WeierstrassCurve N) (C : VariableChange N)
    (hW : W = C • intModel E N) (I : HeightOneSpectrum ℤ) (p : ℕ) [Fact p.Prime]
    (hid : I.asIdeal = Ideal.span {(p:ℤ)}) (good : ¬(p:ℤ) ∣ E.Δ) :
    primeFactor W I = primeFactor (intModel E N) I := by
  classical
  unfold primeFactor
  apply Finset.prod_congr rfl
  intro v hv
  let _ : v.asIdeal.LiesOver (Ideal.span {(p:ℤ)}) :=
    ⟨((congrArg HeightOneSpectrum.asIdeal ((mem_above N I v).mp hv)).trans hid).symm⟩
  let R := v.adicCompletionIntegers N
  let D := v.adicCompletion N
  let _ := BSDGaussianOdd.completed_char v p
  let _ : (intModel E R).IsElliptic := smooth_intModel E p good
  change (W.map (algebraMap N D)).localEulerFactor R = ((intModel E N).map (algebraMap N D)).localEulerFactor R
  rw [hW,←map_variableChange,map_intModel,←map_intModel E (algebraMap R D)]
  exact good_euler_of_change (intModel E R) (C.map (algebraMap N D))

theorem orbit_base_change (E : WeierstrassCurve ℤ) (W : WeierstrassCurve ℚ) (C : VariableChange ℚ)
    (hW : W = C • intModel E ℚ) (N : Type*) [Field N] [NumberField N] :
    W.baseChange N = C.map (algebraMap ℚ N) • intModel E N := by
  change W.map _ = _
  rw [hW,←map_variableChange,map_intModel]

theorem orbit_rank {M : Type*} [Field M] [DecidableEq M] (E W : WeierstrassCurve M)
    (C : VariableChange M) (h : W = C • E) [E.IsElliptic] :
    Module.finrank ℤ W.toAffine.Point = Module.finrank ℤ E.toAffine.Point := by
  subst W
  exact (Affine.Point.equivVariableChange E C).toIntLinearEquiv.finrank_eq

end BSDTwist

/- For an arbitrary elliptic curve over ℚ, a common integral model controls its quadratic base changes. -/

namespace BSDTwist
open WeierstrassCurve NumberField IsDedekindDomain Polynomial HasseWeil

private theorem rational_span (I : HeightOneSpectrum ℤ) :
    I.asIdeal = Ideal.span {(Rat.HeightOneSpectrum.natGenerator I : ℤ)} := by
  have h := Rat.HeightOneSpectrum.span_natGenerator I
  change Ideal.span {(Rat.HeightOneSpectrum.natGenerator I : ℤ)} =
    I.asIdeal.map (Rat.IsIntegralClosure.intEquiv ℤ).toRingHom at h
  rw [show (Rat.IsIntegralClosure.intEquiv ℤ).toRingHom = RingHom.id ℤ from Subsingleton.elim _ _,Ideal.map_id] at h
  exact h.symm

private theorem rational_inj : Function.Injective (Rat.HeightOneSpectrum.natGenerator (R := ℤ)) := by
  intro I J h
  apply HeightOneSpectrum.ext
  rw [rational_span I,rational_span J,h]

variable {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem blocks_of_rational_model (W : WeierstrassCurve ℚ) (A B d : ℤ) (C : VariableChange ℚ)
    (e : W = C • intModel (integralShort A B) ℚ) (smooth : (integralShort A B).Δ ≠ 0)
    (hn : ¬IsSquare (d:ℚ)) (r : K) (sq : r^2 = (d:K))
    : ∃ S : Finset (HeightOneSpectrum ℤ), ∀ p ∉ S, primeFactor (W.baseChange K) p =
       primeFactor W p * primeFactor (intModel (integralShort (d^2*A) (d^3*B)) ℚ) p := by
  classical
  let E := integralShort A B
  have inte : IsIntegral ℤ r := ⟨X^2-Polynomial.C d,monic_X_pow_sub_C _ (by decide),by
    change aeval r (X^2-Polynomial.C d) = 0
    simp only [map_sub,map_pow,aeval_X,aeval_C,sq,algebraMap_int_eq]
    exact sub_self _⟩
  let θ : 𝓞 K := ⟨r,inte⟩
  let n := (2*d).natAbs * E.Δ.natAbs
  let S := n.divisors.preimage (Rat.HeightOneSpectrum.natGenerator (R := ℤ)) rational_inj.injOn
  have d0 : d ≠ 0 := by intro hd; exact hn (by simp [hd])
  have nz : n ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.mpr (mul_ne_zero (by decide) d0)) (Int.natAbs_ne_zero.mpr smooth)
  refine ⟨S,?_⟩
  intro I hi
  let p := Rat.HeightOneSpectrum.natGenerator I
  let _ : Fact p.Prime := ⟨Rat.HeightOneSpectrum.prime_natGenerator I⟩
  have hp : ¬p ∣ n := fun h => hi (Finset.mem_preimage.mpr (Nat.mem_divisors.mpr ⟨h,nz⟩))
  have good : ¬(p:ℤ) ∣ E.Δ := fun h => hp (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)) _)
  have odd : ¬p ∣ (2*d).natAbs := fun h => hp (dvd_mul_of_dvd_left h _)
  rw [orbit_prime_block E _ _ (orbit_base_change E W C e K) I p (rational_span I) good,
      orbit_prime_block E W C e I p (rational_span I) good]
  exact quadratic_block θ A B d hn sq I p (rational_span I) good odd

theorem order_of_rational_model (W : WeierstrassCurve ℚ) (A B d : ℤ) (C : VariableChange ℚ)
    (e : W = C • intModel (integralShort A B) ℚ) (smooth : (integralShort A B).Δ ≠ 0)
    (hn : ¬IsSquare (d:ℚ)) (r : K) (sq : r^2 = (d:K))
    {L F G : ℂ → ℂ} (hL : HasMeromorphicContinuation (W.baseChange K) L)
    (hF : HasMeromorphicContinuation W F)
    (hG : HasMeromorphicContinuation (intModel (integralShort (d^2*A) (d^3*B)) ℚ) G) :
    meromorphicOrderAt L 1 = meromorphicOrderAt F 1 + meromorphicOrderAt G 1 := by
  obtain ⟨S,comp⟩ := blocks_of_rational_model W A B d C e smooth hn r sq
  exact order_of_almost_all_factors _ _ _ S comp hL hF hG

private theorem intModel_elliptic (J : Type*) [Field J] [CharZero J] (E : WeierstrassCurve ℤ) (h : E.Δ ≠ 0) : (intModel E J).IsElliptic := by
  constructor
  rw [intModel,map_Δ,isUnit_iff_ne_zero]
  change (E.Δ : J) ≠ 0
  exact_mod_cast h

theorem rank_of_rational_model [DecidableEq K] (W : WeierstrassCurve ℚ) (A B d : ℤ) (C : VariableChange ℚ)
    (e : W = C • intModel (integralShort A B) ℚ) (smooth : (integralShort A B).Δ ≠ 0)
    (hn : ¬IsSquare (d:ℚ)) (r : K) (sq : r^2 = (d:K)) :
    Module.finrank ℤ (W.baseChange K).toAffine.Point =
      Module.finrank ℤ W.toAffine.Point +
      Module.finrank ℤ (intModel (integralShort (d^2*A) (d^3*B)) ℚ).toAffine.Point := by
  let E := integralShort A B
  let _ := intModel_elliptic ℚ E smooth
  let _ := intModel_elliptic K E smooth
  rw [orbit_rank _ _ _ (orbit_base_change E W C e K),orbit_rank _ _ C e]
  exact quadratic_rank A B d smooth hn r sq

/-- A quadratic generator can be chosen once for the field. For each rational elliptic
curve one may then choose a short integral model, and hence a rational d-twist, before
quantifying over the three meromorphic continuations. -/
theorem all_rational_curves_quadratic_transfer (K : Type*) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] [DecidableEq K] :
    ∃ (d : ℤ) (r : K), ¬IsSquare (d:ℚ) ∧ r^2 = (d:K) ∧
    ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic], ∃ (A B : ℤ) (C : VariableChange ℚ),
      (integralShort A B).Δ ≠ 0 ∧ W = C • intModel (integralShort A B) ℚ ∧
      let T := intModel (integralShort (d^2*A) (d^3*B)) ℚ
      Module.finrank ℤ (W.baseChange K).toAffine.Point =
        Module.finrank ℤ W.toAffine.Point + Module.finrank ℤ T.toAffine.Point ∧
      ∀ (L F G : ℂ → ℂ), HasMeromorphicContinuation (W.baseChange K) L → HasMeromorphicContinuation W F →
        HasMeromorphicContinuation T G → meromorphicOrderAt L 1 = meromorphicOrderAt F 1 + meromorphicOrderAt G 1 := by
  obtain ⟨d,θ,hn,hs⟩ := exists_quadratic_integer K
  refine ⟨d,θ,hn,hs,?_⟩
  intro W hW
  obtain ⟨A,B,C,sm,e⟩ := rational_integral_short W
  exact ⟨A,B,C,sm,e,rank_of_rational_model W A B d C e sm hn (θ:K) hs,
    fun _ _ _ => order_of_rational_model W A B d C e sm hn (θ:K) hs⟩

end BSDTwist

/- Meromorphic continuation transported by equality of Euler products away from finitely many primes. -/

namespace BSDTwist
open WeierstrassCurve IsDedekindDomain NumberField HasseWeil BSDPlaceFibers Filter
open scoped Topology

theorem continuation_of_almost_all_factors {K D M : Type*} [Field K] [Field D] [Field M]
    [NumberField K] [NumberField D] [NumberField M]
    (W : WeierstrassCurve D) (U : WeierstrassCurve K) (V : WeierstrassCurve M)
    (S : Finset (HeightOneSpectrum ℤ)) (comp : ∀ p ∉ S, primeFactor W p = primeFactor U p * primeFactor V p)
    {F G : ℂ → ℂ} (hF : HasMeromorphicContinuation U F) (hG : HasMeromorphicContinuation V G) :
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation W L ∧
      meromorphicOrderAt L 1 = meromorphicOrderAt F 1 + meromorphicOrderAt G 1 := by
  classical
  let D₁ := removedFactors W (overSet D S)
  let D₂ := removedFactors U (overSet K S)
  let D₃ := removedFactors V (overSet M S)
  let N := (F*D₂)*(G*D₃)
  let Q := N/D₁
  have m₁ : Meromorphic D₁ := fun s => (removedFactors_analytic W _ s).meromorphicAt
  have m₂ : Meromorphic D₂ := fun s => (removedFactors_analytic U _ s).meromorphicAt
  have m₃ : Meromorphic D₃ := fun s => (removedFactors_analytic V _ s).meromorphicAt
  have mQ : Meromorphic Q := ((hF.1.mul m₂).mul (hG.1.mul m₃)).div m₁
  have nonzero : meromorphicOrderAt D₁ 1 ≠ ⊤ := by
    have h := (removedFactors_analytic W (overSet D S) 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      (removedFactors_one_ne_zero W _)
    change meromorphicOrderAt (removedFactors W _) 1 ≠ ⊤
    rw [h]
    exact WithTop.zero_ne_top
  have away (s : ℂ) : ∀ᶠ z in 𝓝[≠] s, D₁ z ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (m₁ s)).mp
      (m₁.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨1,nonzero⟩ s)
  have eq (z : ℂ) (hz : 3/2 < z.re) : W.LSeries z * D₁ z = N z := by
    have l := incomplete_hasSum W S hz
    have r := hasSum_int_mul (incomplete_hasSum U S hz) (incomplete_hasSum V S hz)
    rw [incomplete_product W U V S comp] at l
    simpa only [N,D₁,D₂,D₃,Pi.mul_apply,hF.2 z hz,hG.2 z hz] using l.unique r
  let L := fun z : ℂ => if 3/2 < z.re then W.LSeries z else Q z
  have hL : HasMeromorphicContinuation W L := by
    refine ⟨fun s => (mQ s).congr ?_,fun z hz => if_pos hz⟩
    filter_upwards [away s] with z h
    change N z / D₁ z = (if 3/2 < z.re then W.LSeries z else Q z)
    split_ifs with hz
    · exact ((eq_div_iff h).mpr (eq z hz)).symm
    · rfl
  exact ⟨L,hL,order_of_almost_all_factors W U V S comp hL hF hG⟩

end BSDTwist

/- The rational weak BSD conjecture implies its full existential statement
for base changes of rational elliptic curves to quadratic number fields. -/

namespace BSDTwist
open WeierstrassCurve IsDedekindDomain NumberField HasseWeil

theorem rational_pair_weakBSD (K : Type*) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [DecidableEq K] (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (T : WeierstrassCurve ℚ), T.IsElliptic ∧
      (Affine.NumberField.WeakBSD W.toAffine → Affine.NumberField.WeakBSD T.toAffine →
       Affine.NumberField.WeakBSD (W.baseChange K).toAffine) := by
  obtain ⟨d,θ,hn,hs⟩ := exists_quadratic_integer K
  obtain ⟨A,B,C,sm,e⟩ := rational_integral_short W
  let T := intModel (integralShort (d^2*A) (d^3*B)) ℚ
  have dt : (integralShort (d^2*A) (d^3*B)).Δ = d^6*(integralShort A B).Δ := by
    simp [integralShort,Δ,b₂,b₄,b₆,b₈]; ring
  have nd : d ≠ 0 := by intro h; exact hn (by simp [h])
  have hT : T.IsElliptic := by
    constructor
    change IsUnit (((integralShort (d^2*A) (d^3*B)).map (Int.castRingHom ℚ)).Δ)
    rw [map_Δ,isUnit_iff_ne_zero,dt]
    change ((d^6 * (integralShort A B).Δ : ℤ) : ℚ) ≠ 0
    exact_mod_cast mul_ne_zero (pow_ne_zero 6 nd) sm
  refine ⟨T,hT,?_⟩
  rintro ⟨F,hF,oF⟩ ⟨G,hG,oG⟩
  obtain ⟨S,hS⟩ := blocks_of_rational_model W A B d C e sm hn (θ:K) hs
  obtain ⟨L,hL,ord⟩ := continuation_of_almost_all_factors (W.baseChange K) W T S hS hF hG
  refine ⟨L,hL,?_⟩
  rw [ord,oF,oG,rank_of_rational_model W A B d C e sm hn (θ:K) hs,Nat.cast_add]

/-- No continuation over the extension is assumed. It is constructed from the two
rational continuations supplied by the rational weak BSD hypothesis. -/
theorem weakBSD_quadratic_base_change
    (rational : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Affine.NumberField.WeakBSD E.toAffine)
    (K : Type*) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] [DecidableEq K]
    (W : WeierstrassCurve ℚ) [W.IsElliptic] : Affine.NumberField.WeakBSD (W.baseChange K).toAffine := by
  obtain ⟨T,hT,h⟩ := rational_pair_weakBSD K W
  let _ := hT
  exact h (rational W) (rational T)

end BSDTwist

#print axioms BSDTwist.good_euler_of_change

#print axioms BSDTwist.rational_integral_short

#print axioms BSDTwist.orbit_prime_block

#print axioms BSDTwist.all_rational_curves_quadratic_transfer

#print axioms BSDTwist.continuation_of_almost_all_factors

#print axioms BSDTwist.rational_pair_weakBSD

#print axioms BSDTwist.weakBSD_quadratic_base_change
