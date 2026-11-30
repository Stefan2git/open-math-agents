import QuadraticTwistComparison

/-!
# Quadratic base change of an elliptic curve to the Gaussian field

Let E be the nonsingular short integral model y² = x³ + Ax + B, and let
E' be y² = x³ + Ax − B. For any meromorphic continuations of the three
Hasse–Weil series of E over ℚ(i), E over ℚ and E' over ℚ, their central
orders satisfy ord L(E/ℚ(i)) = ord L(E/ℚ) + ord L(E'/ℚ). The proof compares
all rational primes outside 2Δ. It works for all integral A and B for which
the discriminant is nonzero. The named theorem is `BSDTwist.gaussian_order`.

The corresponding algebraic rank identity is unconditional.
`BSDTwist.gaussian_rank_order_transfer` deduces the one-sided BSD inequality
over ℚ(i) from the two rational inequalities and the three continuations.
The file also proves local degree-one and degree-two formulas at places
of arbitrary number fields, with an integer model smooth modulo p.

This proof uses the Gaussian prime decomposition and actual completion
residue field comparisons from the neighboring BSDGaussianPrimeFibers and
BSDGaussianGlobalSquare modules. The twist comparison in
QuadraticTwistComparison is based on the number-field absolute convergence
proof credited in BSDGaussianAnalyticOrder. The Mordell–Weil and Hasse
dependencies are credited in the neighboring QuadraticTwistFactors file.
Use pinned FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53
with the adjacent research modules and their dependencies built.
-/

noncomputable section

namespace BSDTwist
open WeierstrassCurve IsDedekindDomain HasseWeil
variable {K D : Type*} [Field K] [Field D] [Algebra K D] [NumberField K] [NumberField D]
  [Algebra.IsQuadraticExtension K D] [DecidableEq K] [DecidableEq D]

theorem quadratic_rank_transfer_away (A B d : K) [(model A B).IsElliptic] (hn : ¬IsSquare d)
    (r : D) (hr : r^2 = algebraMap K D d) (S : Finset (HeightOneSpectrum ℤ))
    (local_eq : ∀ p ∉ S, primeFactor ((model A B).baseChange D) p =
      primeFactor (model A B) p * primeFactor (twist d A B) p)
    {L F G : ℂ → ℂ} (hL : HasMeromorphicContinuation ((model A B).baseChange D) L)
    (hF : HasMeromorphicContinuation (model A B) F) (hG : HasMeromorphicContinuation (twist d A B) G)
    (hp : (Module.finrank ℤ (model A B).toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt F 1)
    (hm : (Module.finrank ℤ (twist d A B).toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt G 1) :
    (Module.finrank ℤ ((model A B).baseChange D).toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1 := by
  rw [rank_sqrt A B d hn r hr, Nat.cast_add,
      order_of_almost_all_factors _ _ _ S local_eq hL hF hG]
  exact add_le_add hp hm

end BSDTwist

/- Integer Weierstrass models at unramified places of a number field. -/

namespace BSDTwist
open WeierstrassCurve Polynomial IsLocalRing NumberField IsDedekindDomain BSDEulerAssembly ArithmeticFunction

def intModel (E : WeierstrassCurve ℤ) (R : Type*) [CommRing R] : WeierstrassCurve R :=
  E.map (Int.castRingHom R)

theorem map_intModel (E : WeierstrassCurve ℤ) {R S : Type*} [CommRing R] [CommRing S] (j : R →+* S) :
    (intModel E R).map j = intModel E S := by
  unfold intModel
  rw [WeierstrassCurve.map_map]
  exact congrArg E.map (Subsingleton.elim _ _)

theorem smooth_intModel (E : WeierstrassCurve ℤ) (p : ℕ) {R : Type*} [CommRing R] [IsLocalRing R]
    [CharP (ResidueField R) p] (good : ¬(p:ℤ) ∣ E.Δ) : (intModel E R).IsElliptic := by
  constructor
  apply (residue_ne_zero_iff_isUnit _).mp
  change residue R ((E.map (Int.castRingHom R)).Δ) ≠ 0
  rw [WeierstrassCurve.map_Δ]
  simpa using (show (E.Δ : ResidueField R) ≠ 0 from fun h => good ((CharP.intCast_eq_zero_iff _ p _).mp h))

variable {K : Type*} [Field K] [NumberField K]

theorem intModel_local_good (E : WeierstrassCurve ℤ) (P : HeightOneSpectrum (𝓞 K)) (p : ℕ)
    [Fact p.Prime] [P.asIdeal.LiesOver (Ideal.span {(p:ℤ)})] (good : ¬(p:ℤ) ∣ E.Δ)
    [Fintype (ResidueField (P.adicCompletionIntegers K))] [DecidableEq (ResidueField (P.adicCompletionIntegers K))] :
    ((intModel E K).baseChange (P.adicCompletion K)).localPolynomial (P.adicCompletionIntegers K) =
      goodPoly (intModel E (ResidueField (P.adicCompletionIntegers K))) := by
  let R := P.adicCompletionIntegers K
  let _ := BSDGaussianOdd.completed_char P p
  let _ : (intModel E R).IsElliptic := smooth_intModel E p good
  change ((intModel E K).map _).localPolynomial _ = _
  rw [map_intModel, ←map_intModel E (algebraMap R (P.adicCompletion K)),integral_local_good,map_intModel]

def primePoly (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] : ℤ[X] :=
  goodPoly (intModel E (ZMod p))

def standardEuler (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] : ArithmeticFunction ℤ :=
  ofPowerSeries p (PowerSeries.invOfUnit (primePoly E p : PowerSeries ℤ) 1)

theorem intModel_degree_one (E : WeierstrassCurve ℤ) (P : HeightOneSpectrum (𝓞 K)) (p : ℕ)
    [hp : Fact p.Prime] [P.asIdeal.LiesOver (Ideal.span {(p:ℤ)})] (good : ¬(p:ℤ) ∣ E.Δ)
    (degree : P.asIdeal.inertiaDeg ℤ = 1) : factorAt (intModel E K) P = standardEuler E p := by
  classical
  let R := P.adicCompletionIntegers K
  let _ := BSDGaussianOdd.completed_char P p
  have size : Nat.card (ResidueField R) = p := by rw [BSDGaussianOdd.completed_card P p,degree,pow_one]
  let _ : Finite (ResidueField R) := Nat.finite_of_card_ne_zero (size.trans_ne hp.out.ne_zero)
  let _ := Fintype.ofFinite (ResidueField R)
  let f := ZMod.ringEquivOfPrime (ResidueField R) hp.out (Nat.card_eq_fintype_card.symm.trans size)
  have pts := BSDResidueTransport.card_map_equiv (intModel E (ZMod p)) f
  rw [map_intModel] at pts
  have hP := intModel_local_good E P p good
  change ((intModel E K).baseChange (P.adicCompletion K)).localEulerFactor R = _
  unfold localEulerFactor localPowerSeries standardEuler
  rw [hP, size]
  have eq : goodPoly (intModel E (ResidueField R)) = primePoly E p := by
    simp only [goodPoly,primePoly,trace, ←pts, ZMod.card, Fintype.card_eq_nat_card (α := ResidueField R),size]
  rw [eq]

theorem intShort_model (A B : ℤ) (F : Type*) [Field F] :
    intModel (integralShort A B) F = model (A:F) (B:F) := by
  ext <;> simp [intModel,integralShort,model]

theorem goodPoly_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] (V : WeierstrassCurve F) :
    (goodPoly V).coeff 0 = 1 := by simp [goodPoly]

theorem intShort_degree_two (A B d : ℤ) (P : HeightOneSpectrum (𝓞 K)) (p : ℕ)
    [hp : Fact p.Prime] [P.asIdeal.LiesOver (Ideal.span {(p:ℤ)})]
    (good : ¬(p:ℤ) ∣ (integralShort A B).Δ) (odd : p ≠ 2)
    (hn : ¬IsSquare (d : ZMod p)) (degree : P.asIdeal.inertiaDeg ℤ = 2) :
    factorAt (intModel (integralShort A B) K) P = standardEuler (integralShort A B) p *
      standardEuler (integralShort (d^2*A) (d^3*B)) p := by
  classical
  let R := P.adicCompletionIntegers K
  let l := ResidueField R
  let _ := BSDGaussianOdd.completed_char P p
  have size : Nat.card l = p^2 := by rw [BSDGaussianOdd.completed_card P p,degree]
  let _ : Finite l := Nat.finite_of_card_ne_zero (size.trans_ne (pow_ne_zero _ hp.out.ne_zero))
  let _ := Fintype.ofFinite l
  let _ : Algebra (ZMod p) l := (ZMod.castHom (dvd_refl p) l).toAlgebra
  have hc : Fintype.card l = p^2 := Nat.card_eq_fintype_card.symm.trans size
  let _ : Algebra.IsQuadraticExtension (ZMod p) l := by
    constructor
    apply Nat.pow_right_injective hp.out.one_lt
    calc
      _ = Fintype.card l := by simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod p) (V := l)).symm
      _ = _ := hc
  let E := integralShort A B
  let V := model (A : ZMod p) (B : ZMod p)
  let _ : V.IsElliptic := by
    change (model (A : ZMod p) (B : ZMod p)).IsElliptic
    rw [←intShort_model]
    constructor
    rw [intModel, map_Δ, isUnit_iff_ne_zero]
    exact fun h => good ((CharP.intCast_eq_zero_iff (ZMod p) p _).mp h)
  have red : intModel E l = V.baseChange l := by
    rw [model_map, intShort_model]; simp
  have tw : intModel (integralShort (d^2*A) (d^3*B)) (ZMod p) =
      twist (d : ZMod p) (A : ZMod p) (B : ZMod p) := by
    simp [intShort_model,twist]
  have chr : ringChar (ZMod p) ≠ 2 := by rwa [ringChar.eq (ZMod p) p]
  have hp' := inert_euler_polynomial_all (l := l) (d : ZMod p) (A : ZMod p) (B : ZMod p) hn chr
  have hP := intModel_local_good E P p good
  change ((intModel E K).baseChange (P.adicCompletion K)).localEulerFactor R = _
  unfold localEulerFactor localPowerSeries standardEuler primePoly
  rw [hP,size,tw,red,intShort_model A B (ZMod p)]
  exact reindex_product _ _ _ _ hp' (goodPoly_zero _) (goodPoly_zero _) (goodPoly_zero _)

end BSDTwist

/- Comparison of central orders for integral short models over the Gaussian field. -/

namespace BSDTwist
open WeierstrassCurve NumberField IsDedekindDomain BSDPlaceFibers BSDEulerAssembly HasseWeil

private theorem generator_span (I : HeightOneSpectrum ℤ) :
    I.asIdeal = Ideal.span {(Rat.HeightOneSpectrum.natGenerator I : ℤ)} := by
  have h := Rat.HeightOneSpectrum.span_natGenerator I
  have id : (Rat.IsIntegralClosure.intEquiv ℤ).toRingHom = RingHom.id ℤ := Subsingleton.elim _ _
  change Ideal.span {(Rat.HeightOneSpectrum.natGenerator I : ℤ)} = I.asIdeal.map (Rat.IsIntegralClosure.intEquiv ℤ).toRingHom at h
  rw [id,Ideal.map_id] at h
  exact h.symm

private theorem lies_above {K : Type*} [Field K] [NumberField K] {I : HeightOneSpectrum ℤ}
    {p : ℕ} (hp : I.asIdeal = Ideal.span {(p:ℤ)}) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ above K I) :
    v.asIdeal.LiesOver (Ideal.span {(p:ℤ)}) :=
  ⟨((congrArg HeightOneSpectrum.asIdeal ((mem_above K I v).mp hv)).trans hp).symm⟩

private theorem rational_count (I : HeightOneSpectrum ℤ) : (above ℚ I).card = 1 := by
  rw [card_above]
  have sub : (I.asIdeal.primesOver (𝓞 ℚ)).Subsingleton := by
    intro A ha B hb
    have h := congrArg (Ideal.map (algebraMap ℤ (𝓞 ℚ))) (ha.2.over.symm.trans hb.2.over)
    simpa only [Ideal.under,Ideal.map_comap_of_surjective _ (Rat.int_algebraMap_surjective (𝓞 ℚ))] using h
  exact Nat.le_antisymm (Set.ncard_le_one_iff_subsingleton.mpr sub)
    (Nat.one_le_iff_ne_zero.mpr (IsDedekindDomain.primesOver_ncard_ne_zero I.asIdeal _))

theorem rationalBlock (E : WeierstrassCurve ℤ) (I : HeightOneSpectrum ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hid : I.asIdeal = Ideal.span {(p:ℤ)}) (good : ¬(p:ℤ) ∣ E.Δ) :
    primeFactor (intModel E ℚ) I = standardEuler E p := by
  classical
  unfold primeFactor
  calc
    _ = ∏ _v ∈ above ℚ I, standardEuler E p := by
      apply Finset.prod_congr rfl
      intro v hv
      let _ := lies_above hid hv
      apply intModel_degree_one E v p good
      rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m:=1)
        (hK:=IsCyclotomicExtension.singleton_one_of_algebraMap_bijective (fun x => ⟨x,by simp⟩)) p ℚ v.asIdeal hp.out.not_dvd_one,
        Subsingleton.elim (p:ZMod 1) 1,orderOf_one]
    _ = _ := by rw [Finset.prod_const,rational_count,pow_one]

theorem gaussianBlock (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    (A B : ℤ) (I : HeightOneSpectrum ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hid : I.asIdeal = Ideal.span {(p:ℤ)}) (good : ¬(p:ℤ) ∣ (integralShort A B).Δ) (odd : p ≠ 2) :
    primeFactor (intModel (integralShort A B) K) I =
      primeFactor (intModel (integralShort A B) ℚ) I * primeFactor (intModel (integralShort A (-B)) ℚ) I := by
  classical
  let E := integralShort A B
  let T := integralShort A (-B)
  have delta : T.Δ = E.Δ := by simp [T,E,integralShort,Δ,b₂,b₄,b₆,b₈]
  rw [rationalBlock _ I p hid good, rationalBlock _ I p hid (show ¬(p:ℤ) ∣ T.Δ by rwa [delta])]
  have nd : ¬p ∣ 4 := by
    intro hd
    have h : p ∣ 2*2 := hd
    have d2 := (hp.out.dvd_mul.mp h).elim id id
    exact ((Nat.dvd_prime Nat.prime_two).mp d2).elim hp.out.ne_one odd
  have cnt := BSDGaussianEuler.count_unramified (K := K) p nd
  rw [←hid,←card_above] at cnt
  have degree (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ above K I) :
      v.asIdeal.inertiaDeg ℤ = orderOf (p : ZMod 4) := by
    let _ := lies_above hid hv
    exact IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m:=4) p K v.asIdeal nd
  have parity := hp.out.eq_two_or_odd.resolve_left odd
  by_cases spl : p%4=1
  · have order : orderOf (p : ZMod 4) = 1 := by rw [←ZMod.natCast_mod p 4,spl,Nat.cast_one,orderOf_one]
    rw [order,mul_one] at cnt
    have eqT : standardEuler (integralShort A (-B)) p = standardEuler E p := by
      let V := model (A : ZMod p) (B : ZMod p)
      let _ : V.IsElliptic := by
        change (model (A : ZMod p) (B : ZMod p)).IsElliptic
        rw [←intShort_model]
        constructor
        rw [intModel,map_Δ,isUnit_iff_ne_zero]
        exact fun h => good ((CharP.intCast_eq_zero_iff (ZMod p) p _).mp h)
      have hs : IsSquare (-1 : ZMod p) := FiniteField.isSquare_neg_one_iff.mpr (by rw [ZMod.card,spl]; decide)
      have ht := twist_trace (-1 : ZMod p) (A : ZMod p) (B : ZMod p) (by simp)
        (by rwa [ringChar.eq (ZMod p) p])
      rw [(quadraticChar_one_iff_isSquare (by simp : (-1 : ZMod p) ≠ 0)).mpr hs, one_mul] at ht
      have modelT : model (A : ZMod p) (-B : ZMod p) = twist (-1) (A : ZMod p) (B : ZMod p) := by
        simp [twist,show (-1 : ZMod p)^3 = -1 by ring]
      simp only [standardEuler,primePoly,E,intShort_model,Int.cast_neg,modelT,goodPoly,ht]
    rw [eqT]
    unfold primeFactor
    calc
      _ = ∏ _v ∈ above K I, standardEuler E p := by
        apply Finset.prod_congr rfl
        intro v hv
        let _ := lies_above hid hv
        exact intModel_degree_one E v p good ((degree v hv).trans order)
      _ = _ := by rw [Finset.prod_const,cnt,pow_two]
  · have iner : p%4=3 := by omega
    have order : orderOf (p : ZMod 4) = 2 := by
      rw [←ZMod.natCast_mod p 4,iner]
      exact orderOf_eq_prime (by decide) (by decide)
    rw [order] at cnt
    have card : (above K I).card = 1 := by omega
    have hn : ¬IsSquare (-1 : ZMod p) := by rw [FiniteField.isSquare_neg_one_iff,ZMod.card,iner]; simp
    unfold primeFactor
    calc
      _ = ∏ _v ∈ above K I, (standardEuler E p * standardEuler T p) := by
        apply Finset.prod_congr rfl
        intro v hv
        let _ := lies_above hid hv
        have eq := intShort_degree_two A B (-1) v p good odd (by simpa using hn) ((degree v hv).trans order)
        simpa [T,E] using eq
      _ = _ := by rw [Finset.prod_const,card,pow_one]

private theorem generator_injective : Function.Injective (Rat.HeightOneSpectrum.natGenerator (R := ℤ)) := by
  intro I J eq
  apply HeightOneSpectrum.ext
  rw [generator_span I,generator_span J,eq]

theorem gaussian_order (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    (A B : ℤ) (smooth : (integralShort A B).Δ ≠ 0) {L F G : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (intModel (integralShort A B) K) L)
    (hF : HasMeromorphicContinuation (intModel (integralShort A B) ℚ) F)
    (hG : HasMeromorphicContinuation (intModel (integralShort A (-B)) ℚ) G) :
    meromorphicOrderAt L 1 = meromorphicOrderAt F 1 + meromorphicOrderAt G 1 := by
  classical
  let n := 2 * (integralShort A B).Δ.natAbs
  let S := n.divisors.preimage (Rat.HeightOneSpectrum.natGenerator (R := ℤ)) generator_injective.injOn
  apply order_of_almost_all_factors _ _ _ S _ hL hF hG
  intro I hi
  let p := Rat.HeightOneSpectrum.natGenerator I
  let _ : Fact p.Prime := ⟨Rat.HeightOneSpectrum.prime_natGenerator I⟩
  have hn : n ≠ 0 := mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr smooth)
  have hp : ¬p ∣ n := fun h => hi (Finset.mem_preimage.mpr (Nat.mem_divisors.mpr ⟨h,hn⟩))
  apply gaussianBlock K A B I p (generator_span I)
  · intro h
    exact hp (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)) 2)
  · intro h
    exact hp (dvd_mul_of_dvd_left (by rw [h]) _)

theorem gaussian_rank (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    [DecidableEq K] (A B : ℤ) (smooth : (integralShort A B).Δ ≠ 0) :
    Module.finrank ℤ (intModel (integralShort A B) K).toAffine.Point =
      Module.finrank ℤ (intModel (integralShort A B) ℚ).toAffine.Point +
      Module.finrank ℤ (intModel (integralShort A (-B)) ℚ).toAffine.Point := by
  let _ : Algebra.IsQuadraticExtension ℚ K := ⟨(IsCyclotomicExtension.Rat.finrank 4 K).trans (by decide)⟩
  let i := IsCyclotomicExtension.zeta 4 ℚ K
  have prim : IsPrimitiveRoot i 4 := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have hi : i^2 = -1 := (sq_eq_one_iff.mp (show (i^2)^2 = 1 by
    rw [←pow_mul]; exact prim.pow_eq_one)).resolve_left (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  let _ : (model (A:ℚ) (B:ℚ)).IsElliptic := by
    rw [←intShort_model]
    constructor
    rw [intModel,map_Δ,isUnit_iff_ne_zero]
    change ((integralShort A B).Δ : ℚ) ≠ 0
    exact_mod_cast smooth
  have E : (model (A:ℚ) (B:ℚ)).baseChange K = intModel (integralShort A B) K := by
    rw [model_map,intShort_model]; simp
  have T : twist (-1:ℚ) (A:ℚ) (B:ℚ) = intModel (integralShort A (-B)) ℚ := by
    simp [intShort_model,twist,show (-1:ℚ)^3 = -1 by norm_num]
  rw [←E, rank_sqrt _ _ (-1:ℚ) (not_isSquare_of_neg (by norm_num)) i (by simpa using hi),
    intShort_model A B ℚ, T]

/-- For every nonsingular integral short model, the two rational one-sided BSD
inequalities imply the one over the Gaussian field, given the three continuations. -/
theorem gaussian_rank_order_transfer (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    [DecidableEq K] (A B : ℤ) (smooth : (integralShort A B).Δ ≠ 0) {L F G : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (intModel (integralShort A B) K) L)
    (hF : HasMeromorphicContinuation (intModel (integralShort A B) ℚ) F)
    (hG : HasMeromorphicContinuation (intModel (integralShort A (-B)) ℚ) G)
    (hp : (Module.finrank ℤ (intModel (integralShort A B) ℚ).toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt F 1)
    (hm : (Module.finrank ℤ (intModel (integralShort A (-B)) ℚ).toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt G 1) :
    (Module.finrank ℤ (intModel (integralShort A B) K).toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1 := by
  rw [gaussian_order K A B smooth hL hF hG,gaussian_rank K A B smooth,Nat.cast_add]
  exact add_le_add hp hm



end BSDTwist

#print axioms BSDTwist.quadratic_rank_transfer_away

#print axioms BSDTwist.intModel_degree_one

#print axioms BSDTwist.intShort_degree_two

#print axioms BSDTwist.gaussianBlock

#print axioms BSDTwist.gaussian_order

#print axioms BSDTwist.gaussian_rank

#print axioms BSDTwist.gaussian_rank_order_transfer
