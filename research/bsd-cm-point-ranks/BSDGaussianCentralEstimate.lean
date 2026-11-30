import BSDGaussianFiveRankCriterion

/-!
# A positive logarithmic Mellin moment for the parameter-five congruent-number curve

Let a(n) be the coefficients of Mathlib's actual rational elliptic L-function for
y²=x³−25x. The proofs below establish |a(n)| ≤ n, compute all a(n) for n < 13,
and prove strict positivity for the convergent series
2 Σ (a(n)/n) E₁(2πn/√800). Here E₁(x) is defined by its improper real integral.
They also identify this number with the scaled logarithmic Mellin moment on (1,∞).

The kernel checks all the arithmetic and estimates. The Fricke functional equation
and identification of the series with the central derivative are further inputs
for the weak BSD application at the end.

The classical derivative expansion is given in Henri Cohen, A Course in Computational
Algebraic Number Theory, §7.5.3, and in SageMath's elliptic L-series documentation.
The local Hasse estimate used here comes from the credited convergence development
imported by BSDGaussianAnalyticOrder. The new global coefficient estimates, integral
bounds and their specialization use that estimate.
-/

/-! Bounds for the real exponential integral used in the central-derivative series. -/
namespace BSDCentralEstimate
open Set MeasureTheory Real

noncomputable def eOne (x : ℝ) : ℝ := ∫ t in Ioi x, exp (-t) / t

private theorem kernel_le {x t : ℝ} (hx : 0 < x) (ht : x ≤ t) :
    exp (-t) / t ≤ exp (-t) / x :=
  div_le_div_of_nonneg_left (exp_pos _).le hx ht

theorem kernel_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => exp (-t) / t) (Ioi x) := by
  apply ((integrableOn_exp_neg_Ioi x).div_const x).mono'
    ((Real.measurable_exp.comp measurable_neg).div measurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have hxt : x < t := ht
  change ‖exp (-t)/t‖ ≤ exp (-t)/x
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (exp_pos _).le (hx.trans hxt).le)]
  exact kernel_le hx hxt.le

theorem eOne_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ eOne x := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  exact div_nonneg (exp_pos _).le (hx.trans ht).le

theorem eOne_upper {x : ℝ} (hx : 0 < x) : eOne x ≤ exp (-x) / x := calc
  _ ≤ ∫ t : ℝ in Ioi x, exp (-t) / x :=
    setIntegral_mono_on (kernel_integrable hx) ((integrableOn_exp_neg_Ioi x).div_const x)
      measurableSet_Ioi (fun _ ht => kernel_le hx (le_of_lt ht))
  _ = _ := by rw [integral_div, integral_exp_neg_Ioi]

private theorem first_interval :
    Real.log 4 - 3/4 ≤ ∫ t : ℝ in (1/4 : ℝ)..1, exp (-t) / t := by
  have ord : (1/4 : ℝ) ≤ 1 := by norm_num
  have pos : ∀ t ∈ uIcc (1/4 : ℝ) 1, 0 < t := by
    intro t ht
    rw [uIcc_of_le ord] at ht
    linarith [ht.1]
  have i1 : IntervalIntegrable (fun t : ℝ => 1/t) volume (1/4) 1 :=
    (continuousOn_const.div continuousOn_id (fun t ht => (pos t ht).ne')).intervalIntegrable
  have i2 : IntervalIntegrable (fun t : ℝ => exp (-t)/t) volume (1/4) 1 :=
    ((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      (fun t ht => (pos t ht).ne')).intervalIntegrable
  calc
    _ = ∫ t : ℝ in (1/4 : ℝ)..1, (1/t-1) := by
      rw [intervalIntegral.integral_sub i1 intervalIntegrable_const,
          integral_one_div_of_pos (by norm_num) (by norm_num),intervalIntegral.integral_const]
      norm_num
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on ord (i1.sub intervalIntegrable_const) i2
      intro t ht
      have hp : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) ht.1
      apply (le_div_iff₀ hp).mpr
      have a := Real.add_one_le_exp (-t)
      field_simp [hp.ne']
      nlinarith

theorem first_term {x : ℝ} (hx : 0 < x) (small : x ≤ 1/4) : 1 < 2 * eOne x := by
  have one : (∫ t : ℝ in (1/4 : ℝ)..1, exp (-t)/t) ≤ eOne x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1/4:ℝ)≤1)]
    apply setIntegral_mono_set (kernel_integrable hx)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact div_nonneg (exp_pos _).le (hx.trans ht).le
    · exact Filter.Eventually.of_forall (fun t ht => lt_of_le_of_lt small ht.1)
  have logfour : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  linarith [first_interval,Real.log_two_gt_d9]
#print axioms eOne_upper
#print axioms first_term
end BSDCentralEstimate

namespace BSDCentralEstimate
open Real Finset

noncomputable def derivativeTerm (a : ℕ → ℝ) (c : ℝ) (n : ℕ) :=
  2 * (a n / n) * eOne (c*n)

private theorem exp_ratio {c : ℝ} (hc : 1/5 ≤ c) : exp (-c) ≤ 5/6 := by
  have hh : (6/5 : ℝ) ≤ exp c := by linarith [Real.add_one_le_exp c]
  rw [Real.exp_neg, ← one_div]
  calc
    _ ≤ 1 / (6/5 : ℝ) := one_div_le_one_div_of_le (by norm_num) hh
    _ = _ := by norm_num

private theorem kernel_bound {c : ℝ} (hc : 1/5 ≤ c) {n : ℕ} (hn : 0 < n) :
    eOne (c*n) ≤ (5/6:ℝ)^n / ((n:ℝ)/5) := by
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hcr : 0 < c := by linarith
  refine (eOne_upper (mul_pos hcr hnr)).trans (div_le_div₀ (by positivity) ?_ (by positivity) ?_)
  · rw [show -(c*(n:ℝ)) = n * (-c) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (exp_ratio hc) _
  · nlinarith [mul_nonneg (sub_nonneg.mpr hc) hnr.le]

private theorem term_bound (a : ℕ → ℝ) {c : ℝ} (hc : 1/5 ≤ c)
    (major : ∀ n : ℕ, 13 ≤ n → |a n| ≤ 2*n) (k : ℕ) :
    ‖derivativeTerm a c (k+13)‖ ≤ ((4/(13/5:ℝ))*(5/6)^13)*(5/6)^k := by
  let n := k+13
  have hn : 13 ≤ n := by dsimp [n]; omega
  have hnr : (13:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  have apos : |a n / n| ≤ 2 := by
    rw [abs_div,abs_of_pos pos,div_le_iff₀ pos]
    exact major n hn
  have hcp : 0 < c := by linarith
  have nonneg := eOne_nonneg (mul_pos hcp pos)
  change ‖2 * (a n / n) * eOne (c*n)‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg nonneg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 4 * eOne (c*n) := by nlinarith [mul_nonneg (sub_nonneg.mpr apos) nonneg]
    _ ≤ 4*((5/6:ℝ)^n/(13/5)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (kernel_bound hc (by omega : 0<n)).trans
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = _ := by dsimp [n]; rw [pow_add]; ring

private theorem conductor_range :
    1/5 ≤ 2*Real.pi / Real.sqrt 800 ∧ 2*Real.pi / Real.sqrt 800 ≤ 1/4 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 800)
  have pos := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<800)
  constructor
  · apply (le_div_iff₀ pos).mpr
    nlinarith [Real.pi_gt_three]
  · apply (div_le_iff₀ pos).mpr
    nlinarith [Real.pi_lt_d2]

/-- The central-derivative expansion for conductor 800 is positive for every
coefficient sequence satisfying the indicated initial values and tail bound. -/
theorem positive_series (a : ℕ → ℝ)
    (initial : ∀ n < 13, a n = if n=1 then 1 else if n=9 then -3 else 0)
    (major : ∀ n : ℕ, 13 ≤ n → |a n| ≤ 2*n) :
    0 < ∑' n : ℕ, derivativeTerm a (2*Real.pi/Real.sqrt 800) n := by
  let c := 2*Real.pi/Real.sqrt 800
  let B : ℝ := 4/(13/5)*(5/6)^13
  have hc : 1/5 ≤ c := conductor_range.1
  have hcp : 0 < c := by linarith
  have bsum : Summable (fun k : ℕ => B*(5/6:ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B
  have tbound := term_bound a hc major
  have tail : Summable (fun k : ℕ => derivativeTerm a c (k+13)) :=
    bsum.of_norm_bounded tbound
  have whole := (summable_nat_add_iff 13).mp tail
  have tsize : |∑' k : ℕ, derivativeTerm a c (k+13)| ≤ B*6 := calc
    _ ≤ ∑' k : ℕ, ‖derivativeTerm a c (k+13)‖ := norm_tsum_le_tsum_norm tail.norm
    _ ≤ ∑' k : ℕ, B*(5/6:ℝ)^k := tail.norm.tsum_le_tsum tbound bsum
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have pref : ∑ n ∈ range 13, derivativeTerm a c n = 2 * eOne c - (2/3) * eOne (c*9) := by
    have repl : ∀ n ∈ range 13, derivativeTerm a c n =
        2 * ((if n=1 then 1 else if n=9 then -3 else 0 : ℝ)/n) * eOne (c*n) := by
      intro n hn
      rw [derivativeTerm,initial n (mem_range.mp hn)]
    rw [sum_congr rfl repl]
    norm_num [Finset.sum_range_succ]
    ring
  have ninth := kernel_bound hc (by decide : 0 < 9)
  norm_num at ninth
  have first := first_term hcp conductor_range.2
  change 0 < ∑' n : ℕ, derivativeTerm a c n
  rw [← whole.sum_add_tsum_nat_add 13,pref]
  have negtail := (abs_le.mp tsize).1
  dsimp [B] at negtail
  norm_num at negtail
  linarith

#print axioms positive_series
end BSDCentralEstimate

namespace BSDRationalCoefficients
open NumberField IsDedekindDomain Rat.HeightOneSpectrum BSDGaussianEuler
open ArithmeticFunction BSDCMReduction BSDEulerAssembly Filter

noncomputable abbrev place (p : Nat.Primes) : HeightOneSpectrum (𝓞 ℚ) :=
  (primesEquiv (R := 𝓞 ℚ)).symm p

theorem place_lies (p : Nat.Primes) :
    (place p).asIdeal.LiesOver (Ideal.span {(p.val:ℤ)}) := by
  constructor
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have he : (algebraMap ℤ (𝓞 ℚ)) = e.symm.toRingHom := Subsingleton.elim _ _
  change _ = ((Ideal.span {(p.val:ℤ)}).map e.symm.toRingHom).comap (algebraMap ℤ (𝓞 ℚ))
  rw [he]
  exact ((Ideal.span {(p.val:ℤ)}).comap_map_of_bijective e.symm.toRingHom e.symm.bijective).symm

private instance prime_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem at_place (p : Nat.Primes) :
    factorAt (five ℚ) (place p) = rationalFactor p.val := by
  let _ := place_lies p
  exact rational_factor (place p) p.val

private theorem ref_mult (p : Nat.Primes) : (rationalFactor p.val).IsMultiplicative := by
  rw [rationalFactor]
  split_ifs
  · exact isMultiplicative_one
  · exact isMultiplicative_ofPowerSeries_of_isPrimePow _ p.property.isPrimePow _ (by
      simp [PowerSeries.constantCoeff_invOfUnit])

theorem global_mult : (five ℚ).LFunction.IsMultiplicative := by
  apply isMultiplicative_eulerProduct
  intro P
  obtain ⟨p,rfl⟩ := (primesEquiv (R:=𝓞 ℚ)).symm.surjective P
  change (factorAt (five ℚ) (place p)).IsMultiplicative
  rw [at_place]
  exact ref_mult p

private theorem ref_other (p q : Nat.Primes) (ne : p ≠ q) (k : ℕ) :
    rationalFactor q.val (p.val^k) = (1 : ArithmeticFunction ℤ) (p.val^k) := by
  cases k with
  | zero => simpa using (ref_mult q).1
  | succ k =>
    rw [rationalFactor]
    split_ifs
    · rfl
    · have hpow : p.val^(k+1) ≠ 1 := ne_of_gt (one_lt_pow' p.property.one_lt (by omega))
      rw [one_apply_ne hpow,ofPowerSeries_apply q.property.one_lt,
        Function.extend_apply',Pi.zero_apply]
      rintro ⟨j,hj⟩
      cases j with
      | zero => exact hpow (by simpa using hj.symm)
      | succ j =>
        have d : q.val ∣ p.val^(k+1) := hj ▸ dvd_pow_self _ (by omega)
        exact ne (Subtype.ext (((Nat.dvd_prime p.property).mp (q.property.dvd_of_dvd_pow d)).resolve_left q.property.ne_one).symm)

private theorem mul_eq_at_powers (p : Nat.Primes) (f g F G : ArithmeticFunction ℤ)
    (hf : ∀ j, f (p.val^j)=F (p.val^j)) (hg : ∀ j, g (p.val^j)=G (p.val^j)) (k : ℕ) :
    (f*g) (p.val^k)=(F*G) (p.val^k) := by
  simp only [mul_apply]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hab
  have h := (Nat.mem_divisorsAntidiagonal.mp hab).1
  obtain ⟨u,-,hu⟩ := (Nat.dvd_prime_pow p.property).mp (show a ∣ p.val^k from ⟨b,h.symm⟩)
  obtain ⟨v,-,hv⟩ := (Nat.dvd_prime_pow p.property).mp (show b ∣ p.val^k from ⟨a,by simpa [Nat.mul_comm] using h.symm⟩)
  simp [hu,hv,hf,hg]

private theorem prod_other (p : Nat.Primes) (s : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (hs : place p ∉ s) (k : ℕ) :
    (∏ v ∈ s, factorAt (five ℚ) v) (p.val^k) = (1:ArithmeticFunction ℤ) (p.val^k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert v s hv ih =>
    obtain ⟨q,rfl⟩ := (primesEquiv (R:=𝓞 ℚ)).symm.surjective v
    have diff : p≠q := by rintro rfl; exact hs (Finset.mem_insert_self _ _)
    have ns : place p ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hv,at_place]
    simpa using mul_eq_at_powers p _ _ 1 1 (ref_other p q diff) (ih ns) k

theorem prime_power (p : Nat.Primes) (k : ℕ) :
    (five ℚ).LFunction (p.val^k) = rationalFactor p.val (p.val^k) := by
  classical
  have ev := (local_product_limit (five ℚ) (p.val^k)).and
    (eventually_ge_atTop ({place p} : Finset (HeightOneSpectrum (𝓞 ℚ))))
  obtain ⟨s,h,inc⟩ := ev.exists
  have mem : place p ∈ s := inc (Finset.mem_singleton_self _)
  rw [← h,← Finset.mul_prod_erase s _ mem,at_place]
  simpa using mul_eq_at_powers p _ _ _ 1 (fun _ => rfl)
    (prod_other p (s.erase (place p)) (Finset.notMem_erase _ _)) k

#print axioms global_mult
#print axioms prime_power
end BSDRationalCoefficients

namespace BSDRationalCoefficients
open PowerSeries ArithmeticFunction BSDGaussianEuler
noncomputable def inertSeries (p : ℕ) : PowerSeries ℤ :=
  invOfUnit (1 + C (p:ℤ) * X^2) 1

private theorem series_id (p : ℕ) :
    inertSeries p + (inertSeries p * C (p:ℤ))*X^2 = 1 := by
  calc
    _ = inertSeries p * (1 + C (p:ℤ) * X^2) := by ring
    _ = 1 := invOfUnit_mul _ 1 (by simp)

@[simp] theorem inert_zero (p : ℕ) : (inertSeries p).coeff 0 = 1 := by
  simp [inertSeries,coeff_zero_eq_constantCoeff,constantCoeff_invOfUnit]

@[simp] theorem inert_one (p : ℕ) : (inertSeries p).coeff 1 = 0 := by
  have h := congrArg (coeff (R:=ℤ) 1) (series_id p)
  simpa [coeff_mul_X_pow',coeff_one] using h

theorem inert_succ_two (p k : ℕ) :
    (inertSeries p).coeff (k+2) = -(p:ℤ)*(inertSeries p).coeff k := by
  have h := congrArg (coeff (R:=ℤ) (k+2)) (series_id p)
  simp only [map_add,coeff_mul_X_pow,coeff_mul_C,coeff_one,show k+2≠0 by omega,if_false] at h
  linarith

theorem inert_apply (p : ℕ) [hp : Fact p.Prime] (good : ¬p ∣ 10) (inert : p%4=3) (k : ℕ) :
    rationalFactor p (p^k)=(inertSeries p).coeff k := by
  rw [rationalFactor,if_neg good,standard_inert p good inert,ofPowerSeries_apply_pow hp.out.one_lt]
  simp only [inertSeries,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_mul,
    Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X]

theorem inert_size (p : ℕ) (hp : 1 ≤ p) (k : ℕ) :
    |(((inertSeries p).coeff k : ℤ) : ℝ)| ≤ (p:ℝ)^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih _ =>
    rw [inert_succ_two,Int.cast_mul,Int.cast_neg,Int.cast_natCast,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg p),pow_add]
    have a : (p:ℝ) ≤ (p:ℝ)^2 := by
      have h : (1:ℝ) ≤ p := by exact_mod_cast hp
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg (α:=ℝ) p)]
    calc
      _ ≤ p*(p:ℝ)^k := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left a (by positivity)

#print axioms inert_apply
#print axioms inert_size
end BSDRationalCoefficients

namespace BSDRationalCoefficients
open BSDCMReduction BSDGaussianOdd BSDGaussianEuler IsDedekindDomain NumberField IsLocalRing
open ArithmeticFunction WeierstrassCurve BSDEulerAssembly

private theorem card_at (p : Nat.Primes) :
    Nat.card (ResidueField ((place p).adicCompletionIntegers ℚ)) = p.val := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let _ := place_lies p
  have h := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m:=1)
    (hK:=IsCyclotomicExtension.singleton_one_of_algebraMap_bijective (fun x => ⟨x,by simp⟩))
    p.val ℚ (place p).asIdeal p.property.not_dvd_one
  rw [completed_card (place p) p.val,h,Subsingleton.elim (p.val:ZMod 1) 1,orderOf_one,pow_one]

private theorem large_prime_bound (p : Nat.Primes) (large : 4 ≤ p.val) (k : ℕ) :
    |(((five ℚ).LFunction (p.val^k) : ℤ) : ℝ)| ≤ (p.val:ℝ)^k := by
  let P := place p
  let R := P.adicCompletionIntegers ℚ
  let W := (five ℚ).baseChange (P.adicCompletion ℚ)
  have size : Nat.card (ResidueField R)=p.val := card_at p
  let _ : Finite (ResidueField R) := Nat.finite_of_card_ne_zero (size.trans_ne p.property.ne_zero)
  rw [prime_power,← at_place]
  change |((ofPowerSeries (Nat.card (ResidueField R)) (W.localPowerSeries R) (p.val^k) : ℤ) : ℝ)| ≤ _
  rw [size,ofPowerSeries_apply_pow p.property.one_lt]
  have hasse := BSDResearch.local_coefficient_hasse (R:=R) W k
  rw [size] at hasse
  apply hasse.trans
  have base : (2:ℝ) ≤ Real.sqrt (p.val:ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast large
  have two : (k+1:ℝ) ≤ (2:ℝ)^k := by
    clear hasse
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      push_cast
      linarith
  have coeff := two.trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) base k)
  calc
    _ ≤ Real.sqrt (p.val:ℝ)^k * Real.sqrt (p.val:ℝ)^k :=
      mul_le_mul_of_nonneg_right coeff (by positivity)
    _ = _ := by rw [← mul_pow,Real.mul_self_sqrt (by positivity)]

/-- Every integer Dirichlet coefficient of the parameter-five rational curve
is bounded in absolute value by its index. -/
theorem global_size (n : ℕ) : |(((five ℚ).LFunction n : ℤ) : ℝ)| ≤ (n:ℝ) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    let q : Nat.Primes := ⟨p,hp⟩
    let _ : Fact p.Prime := ⟨hp⟩
    push_cast
    by_cases large : 4 ≤ p
    · exact large_prime_bound q large k
    have two_or_three : p=2 ∨ p=3 := by have := hp.two_le; omega
    rcases two_or_three with rfl|rfl
    · rw [prime_power ⟨2,by decide⟩ k]
      change |((rationalFactor 2 (2^k) : ℤ) : ℝ)| ≤ _
      rw [rationalFactor,if_pos (by decide)]
      cases k with
      | zero => simp
      | succ k => rw [one_apply_ne (ne_of_gt (one_lt_pow' (by decide) (by omega)))]; simp
    · rw [prime_power ⟨3,by decide⟩ k]
      change |((rationalFactor 3 (3^k) : ℤ) : ℝ)| ≤ _
      rw [inert_apply 3 (by decide) (by decide)]
      exact inert_size 3 (by decide) k
  | coprime a b ha hb cop ia ib =>
    rw [global_mult.map_mul_of_coprime cop,Int.cast_mul,Nat.cast_mul,abs_mul]
    exact mul_le_mul ia ib (abs_nonneg _) (by positivity)

#print axioms global_size
end BSDRationalCoefficients

namespace BSDRationalCoefficients
open BSDCMReduction BSDGaussianEuler ArithmeticFunction

private theorem bad_power (p : ℕ) [hp : Fact p.Prime] (bad : p ∣ 10) (k : ℕ) (hk : k ≠ 0) :
    (five ℚ).LFunction (p^k) = 0 := by
  have h := prime_power (⟨p,hp.out⟩ : Nat.Primes) k
  change (five ℚ).LFunction (p^k) = rationalFactor p (p^k) at h
  rw [h,rationalFactor,if_pos bad,one_apply_ne (ne_of_gt (one_lt_pow' hp.out.one_lt hk))]

private theorem inert_at_prime (p : ℕ) [hp : Fact p.Prime] (good : ¬p∣10) (hin : p%4=3) :
    (five ℚ).LFunction p = 0 := by
  have h := prime_power (⟨p,hp.out⟩ : Nat.Primes) 1
  change (five ℚ).LFunction (p^1) = rationalFactor p (p^1) at h
  rw [inert_apply p good hin,inert_one,pow_one] at h
  exact h

theorem first_coefficients (n : ℕ) (hn : n < 13) :
    (five ℚ).LFunction n = (if n=1 then 1 else if n=9 then -3 else 0) := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have a2 := bad_power 2 (by decide) 1 (by decide)
  have a4 := bad_power 2 (by decide) 2 (by decide)
  have a8 := bad_power 2 (by decide) 3 (by decide)
  have a5 := bad_power 5 (by decide) 1 (by decide)
  have a3 := inert_at_prime 3 (by decide) (by decide)
  have a7 := inert_at_prime 7 (by decide) (by decide)
  have a11 := inert_at_prime 11 (by decide) (by decide)
  have a9 := prime_power (⟨3,by decide⟩ : Nat.Primes) 2
  change (five ℚ).LFunction 9 = rationalFactor 3 (3^2) at a9
  rw [inert_apply 3 (by decide) (by decide),show 2=0+2 by decide,inert_succ_two,inert_zero] at a9
  norm_num at a2 a4 a8 a5 a9
  have a6 := global_mult.map_mul_of_coprime (show Nat.Coprime 2 3 by decide)
  have a10 := global_mult.map_mul_of_coprime (show Nat.Coprime 2 5 by decide)
  have a12 := global_mult.map_mul_of_coprime (show Nat.Coprime 3 4 by decide)
  norm_num [a2,a3,a4] at a6 a10 a12
  have a1 := global_mult.1
  interval_cases n <;> norm_num [a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12]
#print axioms first_coefficients
end BSDRationalCoefficients

namespace BSDCentralEstimate
open BSDCMReduction BSDRationalCoefficients

/-- The explicit central-derivative series of the rational parameter-five curve.
Identification with the derivative of a continuation uses a functional equation. -/
noncomputable def fiveCentralSum : ℝ := ∑' n : ℕ,
  derivativeTerm (fun k => ((five ℚ).LFunction k : ℝ)) (2*Real.pi/Real.sqrt 800) n

theorem fiveCentralSum_pos : 0 < fiveCentralSum := by
  apply positive_series
  · intro n hn
    rw [first_coefficients n hn]
    split_ifs <;> norm_num
  · intro n hn
    exact (global_size n).trans (by have := Nat.cast_nonneg (α:=ℝ) n; linarith)

/-- If a representative analytic at the center satisfies the classical
central-derivative formula, its meromorphic order is at most one. -/
theorem order_bound_of_derivative_formula (L : ℂ → ℂ) (h : AnalyticAt ℂ L 1)
    (formula : (deriv L 1).re = fiveCentralSum) : meromorphicOrderAt L 1 ≤ 1 := by
  have nonzero : deriv L 1 ≠ 0 := by
    intro hz
    rw [hz,Complex.zero_re] at formula
    exact (ne_of_gt fiveCentralSum_pos) formula.symm
  rw [h.meromorphicOrderAt_eq]
  by_cases zero : L 1 = 0
  · rw [h.analyticOrderAt_eq_one_of_zero_deriv_ne_zero zero nonzero]
    norm_num
  · rw [h.analyticOrderAt_eq_zero.mpr zero]
    norm_num

#print axioms fiveCentralSum_pos
#print axioms order_bound_of_derivative_formula
end BSDCentralEstimate

namespace BSDCentralEstimate
open Set MeasureTheory Real Filter
open scoped Topology

theorem log_kernel_integrable {a : ℝ} (ha : 0<a) :
    IntegrableOn (fun t : ℝ => log t * exp (-a*t)) (Ioi 1) := by
  have iden : IntegrableOn (fun t : ℝ => t * exp (-a*t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (p:=1) (by norm_num) (by norm_num) ha
  apply (iden.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))).mono'
    (Real.measurable_log.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have h : 1<t := ht
  change ‖log t * exp (-a*t)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (log_nonneg h.le) (exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0<t)]) (exp_pos _).le

/-- Logarithmic Mellin moment of one exponential Fourier term. -/
theorem integral_log_kernel {a : ℝ} (ha : 0<a) :
    (∫ t : ℝ in Ioi 1, log t * exp (-a*t)) = eOne a / a := by
  let v (t : ℝ) := exp (-a*t)
  have dv (t : ℝ) : HasDerivAt v (-a*v t) t := by
    simpa [v,mul_comm] using ((hasDerivAt_id t).const_mul (-a)).exp
  have logd (t : ℝ) (ht : t ∈ Ioi (1:ℝ)) : HasDerivAt log (t⁻¹) t :=
    Real.hasDerivAt_log (ne_of_gt (lt_trans zero_lt_one ht))
  have ivd : IntegrableOn (log * (fun t => -a*v t)) (Ioi 1) := by
    simpa [IntegrableOn,Pi.mul_def,v,mul_left_comm] using (log_kernel_integrable ha).const_mul (-a)
  have idv : IntegrableOn ((fun t : ℝ => t⁻¹) * v) (Ioi 1) := by
    apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 1).mono'
      (measurable_inv.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have hon : 1 ≤ t := (show 1<t from ht).le
    change ‖t⁻¹ * exp (-a*t)‖ ≤ exp (-a*t)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hon)) (exp_pos _).le)]
    exact mul_le_of_le_one_left (exp_pos _).le (inv_le_one_of_one_le₀ hon)
  have bot : Tendsto (log*v) (𝓝[>] 1) (𝓝 0) := by
    have H : ContinuousAt (log*v) 1 :=
      (Real.continuousAt_log (by norm_num)).mul (by dsimp [v]; fun_prop)
    simpa using H.continuousWithinAt.tendsto (s:=Ioi 1)
  have top : Tendsto (log*v) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun t : ℝ => t * exp (-a*t)) atTop (𝓝 0) by
        simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      exact mul_nonneg (log_nonneg ht) (exp_pos _).le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos ht]) (exp_pos _).le
  have ibp := integral_Ioi_mul_deriv_eq_deriv_mul logd (fun t _ => dv t) ivd idv bot top
  have iden : (∫ t : ℝ in Ioi 1, t⁻¹*v t) = eOne a := by
    have sc := integral_comp_mul_left_Ioi' (fun x : ℝ => exp (-x)/x) 1 ha
    rw [mul_one,smul_eq_mul,← integral_const_mul] at sc
    rw [eOne,← sc]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp [v]
    rw [neg_mul]
    field_simp
  simp only [iden,sub_self,zero_sub] at ibp
  have rewriteLeft : (fun t : ℝ => log t * (-a * v t)) = (fun t => -a*(log t * v t)) := by
    funext t; ring
  rw [rewriteLeft,integral_const_mul] at ibp
  apply (eq_div_iff ha.ne').mpr
  dsimp [v] at ibp
  nlinarith

#print axioms integral_log_kernel
end BSDCentralEstimate

namespace BSDCentralEstimate
open Set MeasureTheory Real BSDCMReduction

noncomputable abbrev fiveCoeff (n : ℕ) : ℝ := ((five ℚ).LFunction n : ℝ)
noncomputable abbrev fiveScale : ℝ := 2 * Real.pi / Real.sqrt 800

/-- The real Fourier series on the positive imaginary axis, scaled so the
Fricke transformation is t ↦ 1/t. -/
noncomputable def fiveKernel (t : ℝ) : ℝ := ∑' n : ℕ, fiveCoeff n * exp (-(fiveScale*n)*t)

/-- The first logarithmic moment on [1,∞) is the positive central-series
certificate. No functional equation is used in this identity. -/
theorem central_log_integral :
    (2*fiveScale) * (∫ t : ℝ in Ioi 1, log t * fiveKernel t) = fiveCentralSum := by
  let c := fiveScale
  have hc : 0 < c := by dsimp [c,fiveScale]; positivity
  let F (n : ℕ) (t : ℝ) := (2*c*fiveCoeff n)*(log t * exp (-(c*n)*t))
  have termInt (n : ℕ) : IntegrableOn (F n) (Ioi 1) := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [F,fiveCoeff]
    · exact (log_kernel_integrable (by positivity : 0 < c*(n:ℝ))).const_mul _
  have evalInt (n : ℕ) : (∫ t : ℝ in Ioi 1, F n t) = derivativeTerm fiveCoeff c n := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [F,derivativeTerm,fiveCoeff]
    · rw [show F n = (fun t => (2*c*fiveCoeff n)*(log t * exp (-(c*n)*t))) from rfl,
          integral_const_mul,integral_log_kernel (by positivity)]
      dsimp [derivativeTerm]
      have hnr : (n:ℝ) ≠ 0 := by positivity
      field_simp [hc.ne',hnr]
  have normInt (n : ℕ) : (∫ t : ℝ in Ioi 1, ‖F n t‖) = |derivativeTerm fiveCoeff c n| := by
    rw [← evalInt]
    change _ = |∫ t : ℝ in Ioi 1, (2*c*fiveCoeff n) * (log t * exp (-(c*n)*t))|
    rw [integral_const_mul,abs_mul,abs_of_nonneg (show 0 ≤ ∫ t : ℝ in Ioi 1, log t * exp (-(c*n)*t) by
      exact setIntegral_nonneg measurableSet_Ioi (fun t ht => mul_nonneg (log_nonneg (le_of_lt ht)) (exp_pos _).le)),
      ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg (log_nonneg (le_of_lt ht))]
  have summableTerms : Summable (derivativeTerm fiveCoeff c) := by
    by_contra no
    have bad := tsum_eq_zero_of_not_summable no
    exact fiveCentralSum_pos.ne' bad
  have abssum : Summable (fun n : ℕ => ∫ t : ℝ in Ioi 1, ‖F n t‖) := by
    simp_rw [normInt]
    exact summableTerms.abs
  have swap := integral_tsum_of_summable_integral_norm termInt abssum
  simp_rw [evalInt] at swap
  change (2*c) * _ = ∑' n : ℕ, derivativeTerm fiveCoeff c n
  rw [swap,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  change (2*c) * (log t * (∑' n : ℕ, fiveCoeff n * exp (-(c*n)*t))) = ∑' n, F n t
  rw [← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro n
  dsimp [F,c]
  ring

theorem fiveKernel_positive_log_moment :
    0 < ∫ t : ℝ in Ioi 1, log t * fiveKernel t := by
  have pos := fiveCentralSum_pos
  rw [← central_log_integral] at pos
  exact pos_of_mul_pos_right pos (by dsimp [fiveScale]; positivity)

#print axioms central_log_integral
#print axioms fiveKernel_positive_log_moment
end BSDCentralEstimate

namespace BSDCentralEstimate
open BSDCMReduction
/-- The Gaussian rank bound follows from the central derivative identity for an
analytic rational continuation. Its right-half-plane agreement and the Gaussian
continuation hypotheses coincide with the project definitions. -/
theorem gaussian_rank_of_derivative_identity [DecidableEq (CyclotomicField 4 ℚ)]
    (L G : ℂ → ℂ)
    (hq : Meromorphic L ∧ ∀ z : ℂ, 3/2 < z.re → L z = (five ℚ).LSeries z)
    (hg : Meromorphic G ∧ ∀ z : ℂ, 3/2 < z.re → G z = (five (CyclotomicField 4 ℚ)).LSeries z)
    (analytic : AnalyticAt ℂ L 1) (formula : (deriv L 1).re = fiveCentralSum) :
    meromorphicOrderAt G 1 ≤ (Module.finrank ℤ (five (CyclotomicField 4 ℚ)).toAffine.Point : WithTop ℤ) :=
  BSDGaussianGlobal.gaussian_five_rank_criterion L G hq hg
    (order_bound_of_derivative_formula L analytic formula)
#print axioms gaussian_rank_of_derivative_identity
end BSDCentralEstimate
