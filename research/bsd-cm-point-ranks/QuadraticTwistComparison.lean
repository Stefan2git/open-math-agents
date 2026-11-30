import QuadraticTwistFactors

/-!
# Removing finitely many Euler factors in comparisons of elliptic curve L-series

For three curves W, U, V over possibly different number fields, suppose the
product of the local Euler factors of W above each rational prime is the
product of the corresponding blocks for U and V outside a finite exceptional
set. Provided each curve has a meromorphic continuation as in HasseWeil, the
central order of W is the sum of those of U and V. The theorem is
`BSDTwist.order_of_almost_all_factors`. The proof uses the four local
polynomials in Mathlib and their nonvanishing at the inverse residue norm.
It includes the equality of arithmetic-function factors for two split places
at a smooth integral short model and a square twist unit in odd residue
characteristic (`BSDTwist.split_local_euler_factor`).

The half-plane convergence theorem and grouping of places over rational primes
come from BSDGaussianAnalyticOrder and BSDGaussianGlobalSquare in this branch.
The meromorphic identity principle follows the argument of the Formal
Conjectures authors in HasseWeil.HasMeromorphicContinuation.unique.
Use pinned FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53
with the adjacent QuadraticTwistFactors module and its dependencies built.
-/

noncomputable section

/- Split local Euler factors for quadratic twists. -/

namespace BSDTwist
open IsLocalRing WeierstrassCurve Polynomial

variable {R S K D : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field D] [Algebra S D] [IsFractionRing S D]

/-- A smooth integral curve has the same Euler factor after a change of DVR
which induces an isomorphism of residue fields. -/
theorem degree_one_euler_factor (E : WeierstrassCurve R) [E.IsElliptic]
    (j : R →+* S) (f : ResidueField R ≃+* ResidueField S)
    (hj : ∀ x, residue S (j x) = f (residue R x)) :
    (E.map ((algebraMap S D).comp j)).localEulerFactor S =
      (E.map (algebraMap R K)).localEulerFactor R := by
  classical
  have eq : (E.map (residue R)).map f.toRingHom = (E.map j).map (residue S) := by
    ext <;> simp [hj]
  have hp := BSDIntegralChange.polynomial_of_residue_equiv (K := K) (L := D) E (E.map j) f eq
  unfold localEulerFactor localPowerSeries
  rw [←WeierstrassCurve.map_map, ←hp, ←Nat.card_congr f.toEquiv]

/-- Twisting a smooth short integral model by a unit with nonzero square
reduction preserves the local factor in odd residue characteristic. -/
theorem square_twist_euler_factor [Fintype (ResidueField R)] (d A B : R)
    [(integralShort A B).IsElliptic] (hd : IsUnit d) (hs : IsSquare (residue R d))
    (h2 : ringChar (ResidueField R) ≠ 2) :
    ((integralShort (d^2*A) (d^3*B)).map (algebraMap R K)).localEulerFactor R =
      ((integralShort A B).map (algebraMap R K)).localEulerFactor R := by
  classical
  let _ := integral_twist_elliptic d A B hd
  have red : (integralShort A B).map (residue R) = model (residue R A) (residue R B) := by
    ext <;> simp [integralShort,model]
  let _ : (model (residue R A) (residue R B)).IsElliptic := by rw [←red]; infer_instance
  have redT : (integralShort (d^2*A) (d^3*B)).map (residue R) =
      twist (residue R d) (residue R A) (residue R B) := by
    ext <;> simp [integralShort,twist,model]
  have hn := (residue_ne_zero_iff_isUnit d).mpr hd
  have ht := twist_trace (residue R d) (residue R A) (residue R B) hn h2
  rw [(quadraticChar_one_iff_isSquare hn).mpr hs,one_mul] at ht
  unfold localEulerFactor localPowerSeries
  rw [integral_local_good,integral_local_good,red,redT]
  simp only [goodPoly,ht]

variable {T F : Type*} [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]
  [Field F] [Algebra T F] [IsFractionRing T F]

/-- The product over the two split places equals the product for the curve
and its quadratic twist over the base. -/
theorem split_local_euler_factor [Fintype (ResidueField R)] (d A B : R)
    [(integralShort A B).IsElliptic] (hd : IsUnit d) (hs : IsSquare (residue R d))
    (h2 : ringChar (ResidueField R) ≠ 2)
    (j : R →+* S) (f : ResidueField R ≃+* ResidueField S)
    (hj : ∀ x, residue S (j x) = f (residue R x))
    (j' : R →+* T) (f' : ResidueField R ≃+* ResidueField T)
    (hj' : ∀ x, residue T (j' x) = f' (residue R x)) :
    ((integralShort A B).map ((algebraMap S D).comp j)).localEulerFactor S *
      ((integralShort A B).map ((algebraMap T F).comp j')).localEulerFactor T =
    ((integralShort A B).map (algebraMap R K)).localEulerFactor R *
      ((integralShort (d^2*A) (d^3*B)).map (algebraMap R K)).localEulerFactor R := by
  rw [degree_one_euler_factor (K := K) _ j f hj, degree_one_euler_factor (K := K) _ j' f' hj',
    square_twist_euler_factor d A B hd hs h2]

end BSDTwist

/- Nonvanishing of all finite local Euler denominators at the central point. -/

namespace BSDTwist
open WeierstrassCurve IsLocalRing Polynomial

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

def localDenominator (W : WeierstrassCurve K) (s : ℂ) : ℂ :=
  aeval ((Nat.card (ResidueField R) : ℂ) ^ (-s)) (W.localPolynomial R)

theorem denominator_analytic [Finite (ResidueField R)] (W : WeierstrassCurve K) (s : ℂ) :
    AnalyticAt ℂ (localDenominator R W) s := by
  have hn : (Nat.card (ResidueField R) : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := ResidueField R)).ne'
  apply AnalyticAt.aeval_polynomial
  simp only [Complex.cpow_def_of_ne_zero hn]
  fun_prop

theorem denominator_one_ne_zero [Finite (ResidueField R)] (W : WeierstrassCurve K) :
    localDenominator R W 1 ≠ 0 := by
  classical
  let q := Nat.card (ResidueField R)
  let M := ((W.minimal R).reduction R).toAffine.Point
  have hq : 1 < q := Finite.one_lt_card
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hne : (q : ℂ) ≠ 1 := by exact_mod_cast (by omega : q ≠ 1)
  unfold localDenominator
  rw [Complex.cpow_neg_one]
  unfold localPolynomial
  change aeval (q : ℂ)⁻¹ (if _ then 1 - C ((q:ℤ)+1-Nat.card M)*X + C (q:ℤ)*X^2
    else if _ then 1-X else if _ then 1+X else 1) ≠ 0
  split_ifs <;> simp only [map_add,map_sub,map_mul,map_pow,map_one,aeval_X,map_natCast]
  · have hp : 0 < Nat.card M := Nat.card_pos
    have eq : (1-((q:ℂ)+1-(Nat.card M:ℂ))*(q:ℂ)⁻¹+(q:ℂ)*((q:ℂ)⁻¹)^2) = (Nat.card M:ℂ)/(q:ℂ) := by
      field_simp
      ring
    rw [eq]
    exact div_ne_zero (by exact_mod_cast hp.ne') hn
  · intro h
    field_simp at h
    exact hne (by linear_combination h)
  · intro h
    field_simp at h
    have eq : (q:ℂ) + 1 = 0 := by linear_combination h
    have bad : q + 1 = 0 := by exact_mod_cast eq
    omega
  · exact one_ne_zero

theorem denominator_order_zero [Finite (ResidueField R)] (W : WeierstrassCurve K) :
    meromorphicOrderAt (localDenominator R W) 1 = 0 :=
  (denominator_analytic R W 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
    (denominator_one_ne_zero R W)

open IsDedekindDomain NumberField

variable {N : Type*} [Field N] [NumberField N]

def placeDenominator (W : WeierstrassCurve N) (v : HeightOneSpectrum (𝓞 N)) : ℂ → ℂ :=
  localDenominator (v.adicCompletionIntegers N) (W.baseChange (v.adicCompletion N))

def removedFactors (W : WeierstrassCurve N) (S : Finset (HeightOneSpectrum (𝓞 N))) : ℂ → ℂ :=
  ∏ v ∈ S, placeDenominator W v

theorem removedFactors_analytic (W : WeierstrassCurve N) (S : Finset (HeightOneSpectrum (𝓞 N))) (s : ℂ) :
    AnalyticAt ℂ (removedFactors W S) s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [removedFactors,Finset.prod_empty]
    exact analyticAt_const
  | insert v S hv ih =>
    rw [removedFactors,Finset.prod_insert hv]
    let _ : Finite (ResidueField (v.adicCompletionIntegers N)) :=
      Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := N)).toEquiv
    exact (denominator_analytic _ _ s).mul ih

theorem removedFactors_one_ne_zero (W : WeierstrassCurve N) (S : Finset (HeightOneSpectrum (𝓞 N))) :
    removedFactors W S 1 ≠ 0 := by
  classical
  simp only [removedFactors,Finset.prod_apply,Finset.prod_ne_zero_iff]
  intro v _
  let _ : Finite (ResidueField (v.adicCompletionIntegers N)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := N)).toEquiv
  exact denominator_one_ne_zero _ _

theorem removedFactors_order (W : WeierstrassCurve N) (S : Finset (HeightOneSpectrum (𝓞 N)))
    {F : ℂ → ℂ} (hF : MeromorphicAt F 1) :
    meromorphicOrderAt (F * removedFactors W S) 1 = meromorphicOrderAt F 1 := by
  have h := removedFactors_analytic W S 1
  rw [meromorphicOrderAt_mul hF h.meromorphicAt,
      h.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (removedFactors_one_ne_zero W S),add_zero]


end BSDTwist

/- Central orders from a comparison of Hasse–Weil series with finite sets of factors removed. -/

namespace BSDTwist
open NumberField IsDedekindDomain HasseWeil
open scoped Topology

/-- The identity principle, in the punctured-germ form used in
`HasseWeil.HasMeromorphicContinuation.unique`. -/
theorem right_halfplane_germ {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G)
    (eq : ∀ s : ℂ, 3 / 2 < s.re → F s = G s) (x : ℂ) :
    F =ᶠ[𝓝[≠] x] G := by
  have vanish : meromorphicOrderAt (F - G) 2 = ⊤ := meromorphicOrderAt_eq_top_iff.mpr <|
    Filter.eventually_of_mem (nhdsWithin_le_nhds <| (Complex.isOpen_re_gt (3/2)).mem_nhds
      (by norm_num)) fun s hs => sub_eq_zero.mpr (eq s hs)
  have all : meromorphicOrderAt (F - G) x = ⊤ := by
    by_contra hx
    exact (hF.sub hG).exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨x,hx⟩ 2 vanish
  exact (meromorphicOrderAt_eq_top_iff.mp all).mono fun _ hs => sub_eq_zero.mp hs

private theorem removed_meromorphic {J : Type*} [Field J] [NumberField J] (E : WeierstrassCurve J)
    (s : Finset (HeightOneSpectrum (𝓞 J))) : Meromorphic (removedFactors E s) :=
  fun z => (removedFactors_analytic E s z).meromorphicAt

/-- Multiplying by denominators removes local factors. Equality of the resulting
series on the half-plane of convergence gives additivity of the global
meromorphic orders at 1 even if nothing compares the omitted local factors. -/
theorem order_of_incomplete_factorization {N D K : Type*}
    [Field N] [Field D] [Field K] [NumberField N] [NumberField D] [NumberField K]
    (W : WeierstrassCurve N) (U : WeierstrassCurve D) (V : WeierstrassCurve K)
    (S : Finset (HeightOneSpectrum (𝓞 N))) (T : Finset (HeightOneSpectrum (𝓞 D)))
    (B : Finset (HeightOneSpectrum (𝓞 K))) {L F G : ℂ → ℂ}
    (hL : HasMeromorphicContinuation W L) (hF : HasMeromorphicContinuation U F)
    (hG : HasMeromorphicContinuation V G)
    (comparison : ∀ z : ℂ, 3/2 < z.re →
      W.LSeries z * removedFactors W S z =
      (U.LSeries z * removedFactors U T z) * (V.LSeries z * removedFactors V B z)) :
    meromorphicOrderAt L 1 = meromorphicOrderAt F 1 + meromorphicOrderAt G 1 := by
  have mf := hF.1.mul (removed_meromorphic U T)
  have mg := hG.1.mul (removed_meromorphic V B)
  have eq : L * removedFactors W S =ᶠ[𝓝[≠] (1:ℂ)]
      (F * removedFactors U T) * (G * removedFactors V B) := by
    apply right_halfplane_germ (hL.1.mul (removed_meromorphic W S)) (mf.mul mg)
    intro z hz
    simp only [Pi.mul_apply, hL.2 z hz,hF.2 z hz,hG.2 z hz]
    exact comparison z hz
  have o := meromorphicOrderAt_congr eq
  rw [removedFactors_order W S (hL.1 1),meromorphicOrderAt_mul (mf 1) (mg 1),
    removedFactors_order U T (hF.1 1),removedFactors_order V B (hG.1 1)] at o
  exact o

end BSDTwist

/- Analytic realization of finite Dirichlet polynomials at local residue norms. -/

namespace BSDTwist
open Polynomial ArithmeticFunction

def dirichletPoly (q : ℕ) (P : ℤ[X]) : ArithmeticFunction ℤ :=
  ofPowerSeries q (P : PowerSeries ℤ)

theorem polynomial_hasSum (q : ℕ) (hq : 1 < q) (P : ℤ[X]) (s : ℂ) :
    LSeriesHasSum (fun n => (dirichletPoly q P n : ℂ)) s (aeval ((q:ℂ)^(-s)) P) := by
  classical
  let F := fun n => (dirichletPoly q P n : ℂ)
  let t := LSeries.term F s
  have termEq (n : ℕ) : t n = (dirichletPoly q P n : ℂ) * (n:ℂ)^(-s) :=
    LSeries.term_def₀ (by simp [F]) s n
  have away (n : ℕ) (hn : n ∉ Set.range (fun k : ℕ => q^k)) : t n = 0 := by
    rw [termEq,dirichletPoly,ofPowerSeries_apply hq,Function.extend_apply' _ _ _ hn]
    simp
  apply ((Nat.pow_right_injective hq).hasSum_iff away).mp
  have termPow (k : ℕ) : (t ∘ (fun j : ℕ => q^j)) k = (P.coeff k : ℂ) * ((q:ℂ)^(-s))^k := by
    rw [Function.comp_apply,termEq,dirichletPoly,ofPowerSeries_apply_pow hq]
    rw [Polynomial.coeff_coe, Nat.cast_pow, ←Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  simp_rw [funext termPow]
  rw [aeval_def,eval₂_eq_sum]
  apply hasSum_sum_of_ne_finset_zero (s := P.support)
  intro k hk
  rw [Polynomial.notMem_support_iff.mp hk,Int.cast_zero,zero_mul]

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

def localCorrection (W : WeierstrassCurve K) : ArithmeticFunction ℤ :=
  dirichletPoly (Nat.card (IsLocalRing.ResidueField R)) (W.localPolynomial R)

theorem local_cancellation (W : WeierstrassCurve K) :
    localCorrection R W * W.localEulerFactor R = 1 := by
  unfold localCorrection dirichletPoly WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [←map_mul, PowerSeries.mul_invOfUnit, map_one]
  simpa only [Polynomial.constantCoeff_coe,Units.val_one] using local_constant W

theorem localCorrection_hasSum [Finite (IsLocalRing.ResidueField R)] (W : WeierstrassCurve K) (s : ℂ) :
    LSeriesHasSum (fun n => (localCorrection R W n : ℂ)) s (localDenominator R W s) :=
  polynomial_hasSum _ Finite.one_lt_card _ s

end BSDTwist

/- Euler products with the places over finitely many rational primes removed. -/

namespace BSDTwist
open IsDedekindDomain NumberField ArithmeticFunction BSDEulerAssembly BSDPlaceFibers Filter
open scoped Topology Classical
variable {K : Type*} [Field K] [NumberField K]

def primeFactor (W : WeierstrassCurve K) (p : HeightOneSpectrum ℤ) : ArithmeticFunction ℤ :=
  ∏ v ∈ above K p, factorAt W v

def factorCorrection (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℤ :=
  localCorrection (v.adicCompletionIntegers K) (W.baseChange (v.adicCompletion K))

def correction (W : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) : ArithmeticFunction ℤ :=
  ∏ v ∈ S, factorCorrection W v

def incompleteCoeffs (W : WeierstrassCurve K) (S : Finset (HeightOneSpectrum ℤ)) : ArithmeticFunction ℤ :=
  W.LFunction * correction W (overSet K S)

theorem cancel_over (W : WeierstrassCurve K) (S : Finset (HeightOneSpectrum ℤ)) :
    (∏ p ∈ S, primeFactor W p) * correction W (overSet K S) = 1 := by
  classical
  unfold primeFactor correction
  rw [←prod_overSet,←Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ => (mul_comm _ _).trans (local_cancellation _ _)

/-- Stabilization of the input coefficients implies stabilization of their convolution. -/
theorem mul_stabilizes {ι : Type*} {l : Filter ι} {f g : ι → ArithmeticFunction ℤ}
    {F G : ArithmeticFunction ℤ} (hf : ∀ n, ∀ᶠ i in l, f i n = F n)
    (hg : ∀ n, ∀ᶠ i in l, g i n = G n) (n : ℕ) :
    ∀ᶠ i in l, (f i*g i) n = (F*G) n := by
  classical
  have all := (eventually_all_finite n.divisorsAntidiagonal.finite_toSet).mpr
    (fun ab (_ : ab ∈ n.divisorsAntidiagonal) => (hf ab.1).and (hg ab.2))
  filter_upwards [all] with i hi
  simp only [mul_apply]
  exact Finset.sum_congr rfl fun ab ha => congrArg₂ (·*·) (hi ab ha).1 (hi ab ha).2

theorem incomplete_limit (W : WeierstrassCurve K) (S : Finset (HeightOneSpectrum ℤ)) (n : ℕ) :
    ∀ᶠ t : Finset (HeightOneSpectrum ℤ) in atTop,
      (∏ p ∈ t \ S, primeFactor W p) n = incompleteCoeffs W S n := by
  classical
  have full (k : ℕ) : ∀ᶠ t : Finset (HeightOneSpectrum ℤ) in atTop,
      (∏ p ∈ t, primeFactor W p) k = W.LFunction k := by
    simpa only [prod_overSet,primeFactor] using (cofinal K).eventually (local_product_limit W k)
  have st := mul_stabilizes (f := fun t => ∏ p ∈ t, primeFactor W p)
    (g := fun _ => correction W (overSet K S)) full (fun _ => Eventually.of_forall fun _ => rfl) n
  filter_upwards [eventually_ge_atTop S,st] with t ht stable
  have eq : (∏ p ∈ t, primeFactor W p) * correction W (overSet K S) =
      ∏ p ∈ t \ S, primeFactor W p := by
    rw [←Finset.prod_sdiff ht, mul_assoc,cancel_over,mul_one]
  exact (congrArg (fun a : ArithmeticFunction ℤ => a n) eq).symm.trans stable

theorem incomplete_product {D M : Type*} [Field D] [Field M] [NumberField D] [NumberField M]
    (W : WeierstrassCurve D) (U : WeierstrassCurve K) (V : WeierstrassCurve M)
    (S : Finset (HeightOneSpectrum ℤ))
    (local_eq : ∀ p ∉ S, primeFactor W p = primeFactor U p * primeFactor V p) :
    incompleteCoeffs W S = incompleteCoeffs U S * incompleteCoeffs V S := by
  classical
  ext n
  have st := mul_stabilizes (incomplete_limit U S) (incomplete_limit V S) n
  obtain ⟨t,l,r⟩ := ((incomplete_limit W S n).and st).exists
  have eq : (∏ p ∈ t \ S, primeFactor W p) =
      (∏ p ∈ t \ S, primeFactor U p) * (∏ p ∈ t \ S,primeFactor V p) := by
    rw [←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => local_eq p (Finset.mem_sdiff.mp hp).2
  exact l.symm.trans ((congrArg (fun a : ArithmeticFunction ℤ => a n) eq).trans r)

end BSDTwist

/- Equality of Euler factors outside finitely many rational primes controls the central order. -/

namespace BSDTwist
open Polynomial WeierstrassCurve IsDedekindDomain NumberField IsLocalRing ArithmeticFunction BSDPlaceFibers HasseWeil

theorem hasSum_int_mul {f g : ArithmeticFunction ℤ} {s a b : ℂ}
    (hf : LSeriesHasSum (fun n => (f n : ℂ)) s a) (hg : LSeriesHasSum (fun n => (g n : ℂ)) s b) :
    LSeriesHasSum (fun n => ((f*g) n : ℂ)) s (a*b) := by
  change LSeriesHasSum (fun n => (((f*g : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) n)) s _
  rw [intCoe_mul]
  exact ArithmeticFunction.LSeriesHasSum_mul (f := (f : ArithmeticFunction ℂ)) (g := (g : ArithmeticFunction ℂ)) hf hg

variable {K : Type*} [Field K] [NumberField K]

theorem correction_hasSum (W : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) :
    LSeriesHasSum (fun n => (correction W S n : ℂ)) s (removedFactors W S s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [correction,removedFactors,dirichletPoly] using
      polynomial_hasSum 2 (by decide) (1 : ℤ[X]) s
  | insert v S hv ih =>
    rw [correction,Finset.prod_insert hv,removedFactors,Finset.prod_insert hv,Pi.mul_apply]
    let _ : Finite (ResidueField (v.adicCompletionIntegers K)) :=
      Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
    exact hasSum_int_mul (localCorrection_hasSum _ _ s) ih

theorem incomplete_hasSum (W : WeierstrassCurve K) (S : Finset (HeightOneSpectrum ℤ))
    {s : ℂ} (hs : 3/2 < s.re) :
    LSeriesHasSum (fun n => (incompleteCoeffs W S n : ℂ)) s (W.LSeries s * removedFactors W (overSet K S) s) :=
  hasSum_int_mul (BSDResearch.LSeriesSummable_of_three_halves_lt_re W hs).LSeriesHasSum (correction_hasSum W _ s)

/-- Rational prime blocks may differ arbitrarily in the finite exceptional set. -/
theorem order_of_almost_all_factors {D M : Type*} [Field D] [Field M] [NumberField D] [NumberField M]
    (W : WeierstrassCurve D) (U : WeierstrassCurve K) (V : WeierstrassCurve M)
    (S : Finset (HeightOneSpectrum ℤ))
    (local_eq : ∀ p ∉ S, primeFactor W p = primeFactor U p * primeFactor V p)
    {L F G : ℂ → ℂ} (hL : HasMeromorphicContinuation W L) (hF : HasMeromorphicContinuation U F)
    (hG : HasMeromorphicContinuation V G) :
    meromorphicOrderAt L 1 = meromorphicOrderAt F 1 + meromorphicOrderAt G 1 := by
  apply order_of_incomplete_factorization W U V (overSet D S) (overSet K S) (overSet M S) hL hF hG
  intro z hz
  have l := incomplete_hasSum W S hz
  have r := hasSum_int_mul (incomplete_hasSum U S hz) (incomplete_hasSum V S hz)
  rw [incomplete_product W U V S local_eq] at l
  exact l.unique r

end BSDTwist

#print axioms BSDTwist.split_local_euler_factor

#print axioms BSDTwist.denominator_order_zero

#print axioms BSDTwist.removedFactors_order

#print axioms BSDTwist.polynomial_hasSum

#print axioms BSDTwist.local_cancellation

#print axioms BSDTwist.incomplete_product

#print axioms BSDTwist.order_of_almost_all_factors
