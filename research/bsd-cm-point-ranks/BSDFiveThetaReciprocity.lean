import BSDFiveCentralOrders

namespace BSDFiveReflection
open MeasureTheory Real BSDCentralEstimate BSDCMReduction

/-- The real Gamma-product kernel in the desk statement, with d logarithmic variables. -/
noncomputable def kernel (d : ℕ) (t : ℝ) : ℝ :=
  ∫ u : Fin d → ℝ, exp (-(t * exp (-(∑ i, u i)) + ∑ i, exp (u i)))

noncomputable def theta {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) (x : ℝ) : ℂ :=
  ∑' n : ℕ, (E.LFunction n : ℂ) * (kernel (Module.finrank ℚ K - 1) (n*x) : ℂ)

theorem kernel_zero (t : ℝ) : kernel 0 t=exp (-t) := by
  rw [kernel, Measure.volume_pi_eq_dirac (fun _ => (0:ℝ))]
  simp

theorem theta_rat (x : ℝ) : theta (five ℚ) x = (fiveKernel (x/fiveScale) : ℂ) := by
  have ha : 0<fiveScale := by dsimp [fiveScale]; positivity
  rw [theta,fiveKernel,Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [Module.finrank_self, Nat.sub_self,kernel_zero]
  have eq : -(fiveScale*(n:ℝ))*(x/fiveScale) = -((n:ℝ)*x) := by field_simp
  rw [eq,Complex.ofReal_mul]
  simp [fiveCoeff]

theorem rational_reflection (x : ℝ) (hx : 0<x) :
    theta (five ℚ) (fiveScale^2/x) = (-1 / (fiveScale^2 : ℝ) : ℂ) * (x:ℂ)^2 * theta (five ℚ) x := by
  have ha : 0<fiveScale := by dsimp [fiveScale]; positivity
  have h := BSDFive.elliptic_fricke (x/fiveScale) (div_pos hx ha)
  have e : fiveScale^2/x/fiveScale = 1/(x/fiveScale) := by field_simp
  rw [theta_rat,theta_rat,e,h]
  push_cast
  field_simp

/-- Multiplicative convolution, written using logarithmic Haar coordinates. -/
noncomputable def convolution (F G : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u : ℝ, F (exp u) * G (x / exp u)

/-- The constants and signs multiply under multiplicative convolution.
This identity only uses the change of variables u ↦ log c − u. -/
theorem convolution_reflect (F G : ℝ → ℝ) (c d e f : ℝ) (hc : 0<c) (hd : 0<d)
    (hF : ∀ x : ℝ, 0<x → F (c/x) = (e/c)*x^2*F x)
    (hG : ∀ x : ℝ, 0<x → G (d/x) = (f/d)*x^2*G x) (x : ℝ) (hx : 0<x) :
    convolution F G (c*d/x) = (e*f/(c*d))*x^2*convolution F G x := by
  let H := fun u : ℝ => F (exp u) * G ((c*d/x)/exp u)
  change (∫ u : ℝ, H u) = _
  rw [← integral_sub_left_eq_self H volume (log c)]
  have trans (u : ℝ) : H (log c-u) =
      ((e*f/(c*d))*x^2)*(F (exp u)*G (x/exp u)) := by
    dsimp [H]
    rw [exp_sub,exp_log hc]
    have eq : c*d/x/(c/exp u) = d/(x/exp u) := by field_simp
    rw [eq,hF _ (exp_pos u),hG _ (div_pos hx (exp_pos u))]
    field_simp
  simp_rw [trans]
  rw [integral_const_mul,convolution]

#print axioms kernel_zero
#print axioms theta_rat
#print axioms rational_reflection
#print axioms convolution_reflect
end BSDFiveReflection

/-! The real Gamma-integral substitution below is due to @timlantin, from the
merged Left to Solve Mellin proof (blob 9384a4374b229d9c66a45f69854c976623a2cc75,
Apache 2.0). The Gamma-product kernel is due to @perturbedmuffin and @theopavlove. -/

namespace BSDFiveReflection
open MeasureTheory Real Set Filter BSDCentralEstimate BSDCMReduction

noncomputable def profile (t u : ℝ) : ℝ := exp (-(t/exp u + exp u))

theorem kernel_one (t : ℝ) : kernel 1 t= ∫ u : ℝ, profile t u := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have h := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp e.measurableEmbedding (profile t)
  convert h using 1
  unfold kernel
  congr 1
  funext u
  simp [profile,exp_neg,div_eq_mul_inv]

lemma integral_rexp_mul_exp_neg_exp {σ : ℝ} (hσ : 0 < σ) :
    ∫ u : ℝ, Real.exp (σ * u) * Real.exp (-Real.exp u) = Real.Gamma σ := by
  rw [Real.Gamma_eq_integral hσ]
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun y : ℝ => Real.exp (-y) * y ^ (σ - 1))
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at h
  rw [h]
  congr 1
  funext u
  rw [abs_of_pos (Real.exp_pos u), smul_eq_mul, ← Real.exp_mul, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

lemma integrable_rexp_mul_exp_neg_exp {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun u : ℝ => Real.exp (σ * u) * Real.exp (-Real.exp u)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_rexp_mul_exp_neg_exp hσ]
  exact (Real.Gamma_pos_of_pos hσ).ne'

theorem exp_neg_bound {y : ℝ} (hy : 0<y) : exp (-y) ≤ 2/y^2 := by
  have h := Real.pow_div_factorial_le_exp y hy.le 2
  norm_num at h
  rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (sq_pos_of_pos hy)]
  linarith

theorem profile_bound {t : ℝ} (ht : 0<t) (u : ℝ) :
    profile t u ≤ (2/t^2)*(exp (2*u) * exp (-exp u)) := by
  have h := mul_le_mul_of_nonneg_right (exp_neg_bound (div_pos ht (exp_pos u))) (exp_pos (-exp u)).le
  have ht1 : profile t u = exp (-(t/exp u)) * exp (-exp u) := by
    rw [profile,←exp_add]; congr 1; ring
  rw [ht1]
  apply h.trans_eq
  rw [show (2:ℝ)*u=u+u by ring,exp_add]
  field_simp

theorem profile_int {t : ℝ} (ht : 0<t) : Integrable (profile t) := by
  apply (Integrable.const_mul (integrable_rexp_mul_exp_neg_exp (by norm_num : (0:ℝ)<2)) (2/t^2)).mono'
  · exact (show Continuous (profile t) by
      exact Real.continuous_exp.comp (((continuous_const (y:=t)).div Real.continuous_exp (fun u => (exp_pos u).ne')).add Real.continuous_exp).neg).aestronglyMeasurable
  · filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < profile t u from exp_pos _)]
    exact profile_bound ht u

theorem kernel_one_bound {t : ℝ} (ht : 0<t) : kernel 1 t ≤ 2/t^2 := by
  rw [kernel_one]
  have h := integral_mono (profile_int ht)
    ((integrable_rexp_mul_exp_neg_exp (by norm_num : (0:ℝ)<2)).const_mul (2/t^2)) (profile_bound ht)
  rw [integral_const_mul,integral_rexp_mul_exp_neg_exp (by norm_num : (0:ℝ)<2)] at h
  simpa using h

theorem profile_shift {m : ℝ} (hm : 0 < m) (n x u : ℝ) :
    exp (-(m*exp u)) * exp (-(n*(x/exp u))) = profile (m*n*x) (u+log m) := by
  rw [profile, exp_add, exp_log hm,← exp_add]
  congr 1
  field_simp
  ring

theorem pair_int {m n x : ℝ} (hm : 0 < m) (hn : 0 < n) (hx : 0<x) :
    Integrable (fun u : ℝ => exp (-(m*exp u)) * exp (-(n*(x/exp u)))) := by
  simp_rw [profile_shift hm]
  exact (profile_int (mul_pos (mul_pos hm hn) hx)).comp_add_right _

theorem integral_pair {m : ℝ} (hm : 0 < m) (n x : ℝ) :
    (∫ u : ℝ, exp (-(m*exp u)) * exp (-(n*(x/exp u)))) = kernel 1 (m*n*x) := by
  simp_rw [profile_shift hm]
  rw [integral_add_right_eq_self,kernel_one]

#print axioms kernel_one
#print axioms kernel_one_bound
#print axioms pair_int
#print axioms integral_pair
end BSDFiveReflection

namespace BSDFiveReflection
open MeasureTheory Real Set

noncomputable def term (a : ArithmeticFunction ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  a n * exp (-((n:ℝ)*t))

noncomputable def series (a : ArithmeticFunction ℝ) (t : ℝ) : ℝ := ∑' n, term a t n

noncomputable def weight (a : ArithmeticFunction ℝ) (n : ℕ) : ℝ := |a n| / (n:ℝ)^2

theorem term_summable (a : ArithmeticFunction ℝ) (ha : Summable (weight a)) {x : ℝ} (hx : 0 < x) :
    Summable fun n => ‖term a x n‖ := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (ha.mul_left (2/x^2))
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [term,weight]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [term,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (exp_neg_bound (mul_pos hn' hx)) (abs_nonneg _)).trans_eq
  unfold weight
  field_simp

noncomputable def pairTerm (a b : ArithmeticFunction ℝ) (x : ℝ) (p : ℕ × ℕ) (u : ℝ) : ℝ :=
  term a (exp u) p.1 * term b (x/exp u) p.2

theorem integrated_pair (a b : ArithmeticFunction ℝ) (x : ℝ) (p : ℕ × ℕ) :
    (∫ u : ℝ, pairTerm a b x p u) =
      a p.1*b p.2*kernel 1 ((p.1:ℝ)*p.2*x) := by
  obtain ⟨m,n⟩ := p
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [pairTerm,term]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  simp only [pairTerm,term]
  simp_rw [show ∀ u : ℝ, (a m*exp (-((m:ℝ)*exp u)))*(b n*exp (-((n:ℝ)*(x/exp u)))) =
      (a m*b n)*(exp (-((m:ℝ)*exp u))*exp (-((n:ℝ)*(x/exp u)))) by intro u; ring]
  rw [integral_const_mul,integral_pair hm']

theorem pairTerm_integrable (a b : ArithmeticFunction ℝ) {x : ℝ} (hx : 0 < x) (p : ℕ × ℕ) :
    Integrable (pairTerm a b x p) := by
  obtain ⟨m,n⟩ := p
  change Integrable (fun u : ℝ => term a (exp u) m * term b (x/exp u) n)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [term]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [term]
  have h := (pair_int (by exact_mod_cast hm : (0:ℝ) < m) (by exact_mod_cast hn : (0:ℝ) < n) hx).const_mul (a m*b n)
  convert h using 1
  funext u
  simp only [term]
  ring

theorem norm_integrated_pair (a b : ArithmeticFunction ℝ) (x : ℝ) (p : ℕ × ℕ) :
    (∫ u : ℝ, ‖pairTerm a b x p u‖) =
      |a p.1| * |b p.2| * kernel 1 ((p.1:ℝ)*p.2*x) := by
  rcases Nat.eq_zero_or_pos p.1 with h | h
  · simp [pairTerm,term,h]
  have hm : (0:ℝ) < p.1 := by exact_mod_cast h
  have eq (u : ℝ) : ‖pairTerm a b x p u‖ =
      (|a p.1| * |b p.2|)*(exp (-((p.1:ℝ)*exp u))*exp (-((p.2:ℝ)*(x/exp u)))) := by
    simp only [pairTerm,term,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    ring
  simp_rw [eq]
  rw [integral_const_mul,integral_pair hm]

theorem pair_norm_summable (a b : ArithmeticFunction ℝ) (ha : Summable (weight a))
    (hb : Summable (weight b)) {x : ℝ} (hx : 0 < x) :
    Summable (fun p : ℕ × ℕ => ∫ u : ℝ, ‖pairTerm a b x p u‖) := by
  have h := (summable_mul_of_summable_norm ha.norm hb.norm).mul_left (2/x^2)
  apply Summable.of_nonneg_of_le (fun p => integral_nonneg fun u => norm_nonneg _) _ h
  rintro ⟨m,n⟩
  rw [norm_integrated_pair]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [weight]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [weight]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply (mul_le_mul_of_nonneg_left (kernel_one_bound (mul_pos (mul_pos hm' hn') hx))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
  change _ = (2/x^2)*((|a m|/(m:ℝ)^2)*(|b n|/(n:ℝ)^2))
  field_simp

theorem convolution_pair_sum (a b : ArithmeticFunction ℝ) (ha : Summable (weight a))
    (hb : Summable (weight b)) {x : ℝ} (hx : 0 < x) :
    convolution (series a) (series b) x =
      ∑' p : ℕ × ℕ, a p.1*b p.2*kernel 1 ((p.1:ℝ)*p.2*x) := by
  have eq (u : ℝ) : series a (exp u) * series b (x/exp u) = ∑' p, pairTerm a b x p u :=
    tsum_mul_tsum_of_summable_norm (term_summable a ha (exp_pos u))
      (term_summable b hb (div_pos hx (exp_pos u)))
  unfold convolution
  simp_rw [eq]
  rw [← integral_tsum_of_summable_integral_norm (pairTerm_integrable a b hx) (pair_norm_summable a b ha hb hx)]
  simp_rw [integrated_pair]

#print axioms convolution_pair_sum
end BSDFiveReflection

namespace BSDFiveReflection
open MeasureTheory Real Set BSDCentralEstimate BSDCMReduction

theorem convolution_coefficients (a b : ArithmeticFunction ℝ) (ha : Summable (weight a))
    (hb : Summable (weight b)) {x : ℝ} (hx : 0 < x) :
    convolution (series a) (series b) x =
      ∑' n : ℕ, (a*b) n*kernel 1 ((n:ℝ)*x) := by
  let z := fun p : ℕ × ℕ => a p.1*b p.2*kernel 1 ((p.1:ℝ)*p.2*x)
  have sz : Summable z := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (pair_norm_summable a b ha hb hx)
    intro p
    change ‖a p.1*b p.2*kernel 1 ((p.1:ℝ)*p.2*x)‖ ≤ _
    rw [←integrated_pair a b x p]
    exact norm_integral_le_integral_norm _
  let mult := fun p : ℕ × ℕ => p.1*p.2
  have fiber (n : ℕ) : (∑' p : mult ⁻¹' {n}, z p.val) = (a*b) n*kernel 1 ((n:ℝ)*x) := by
    by_cases hn : n=0
    · subst n
      have vanish (p : mult ⁻¹' {0}) : z p.val=0 := by
        have h : p.val.1*p.val.2=0 := p.prop
        rcases Nat.mul_eq_zero.mp h with h | h <;> simp [z,h]
      simp [vanish]
    · have setEq : mult ⁻¹' {n} = ↑n.divisorsAntidiagonal := by ext p; simp [mult,hn]
      rw [setEq, Finset.tsum_subtype' _ z, ArithmeticFunction.mul_apply,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have eq : (p.1:ℝ)*p.2=n := by exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1
      simp [z,eq]
  rw [convolution_pair_sum a b ha hb hx]
  exact (show (∑' n, (a*b) n*kernel 1 ((n:ℝ)*x)) = ∑' p, z p from
    (by simpa only [fiber] using (sz.hasSum.tsum_fiberwise mult).tsum_eq)).symm

/-- A Dirichlet convolution of two coefficient sequences inherits a functional
equation for the degree-two Gamma kernel when both degree-one theta series reflect. -/
theorem degree_two_reflection (a b : ArithmeticFunction ℝ) (ha : Summable (weight a))
    (hb : Summable (weight b)) (c d e f : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hF : ∀ t : ℝ, 0 < t → series a (c/t) = (e/c)*t^2*series a t)
    (hG : ∀ t : ℝ, 0 < t → series b (d/t) = (f/d)*t^2*series b t)
    (x : ℝ) (hx : 0 < x) :
    (∑' n : ℕ, (a*b) n * kernel 1 ((n:ℝ)*(c*d/x))) =
      (e*f/(c*d))*x^2*(∑' n : ℕ, (a*b) n * kernel 1 ((n:ℝ)*x)) := by
  rw [←convolution_coefficients a b ha hb (div_pos (mul_pos hc hd) hx),
    ←convolution_coefficients a b ha hb hx]
  exact convolution_reflect _ _ c d e f hc hd hF hG x hx

#print axioms degree_two_reflection

noncomputable abbrev rationalCoeffs : ArithmeticFunction ℝ := ((five ℚ).LFunction : ArithmeticFunction ℝ)

theorem rat_weight : Summable (weight rationalCoeffs) := by
  have hs := (BSDResearch.LSeriesSummable_of_three_halves_lt_re (five ℚ) (s:=2) (by norm_num)).norm
  apply hs.congr
  intro n
  rw [LSeries.norm_term_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [weight]
  · simp [weight,rationalCoeffs,hn.ne']

theorem rational_series (x : ℝ) : theta (five ℚ) x = (series rationalCoeffs x:ℂ) := by
  rw [theta,series,Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [Module.finrank_self,Nat.sub_self,kernel_zero]
  simp [term,rationalCoeffs]

theorem theta_gaussian (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    {x : ℝ} (hx : 0<x) :
    theta (five K) x = (convolution (series rationalCoeffs) (series rationalCoeffs) x : ℂ) := by
  have dim : Module.finrank ℚ K = 2 := (IsCyclotomicExtension.Rat.finrank 4 K).trans (by decide)
  rw [theta,dim,convolution_coefficients _ _ rat_weight rat_weight hx,Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [BSDGaussianGlobal.lfunction_square K,pow_two,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  push_cast
  rfl

theorem gaussian_reflection (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    {x : ℝ} (hx : 0<x) :
    theta (five K) (fiveScale^4/x) = (1 / (fiveScale^4 : ℝ) : ℂ) * (x:ℂ)^2 * theta (five K) x := by
  have ha : 0<fiveScale := by dsimp [fiveScale]; positivity
  have h (t : ℝ) (ht : 0 < t) : series rationalCoeffs (fiveScale^2/t) =
      (-1/fiveScale^2)*t^2*series rationalCoeffs t := by
    have q := rational_reflection t ht
    rw [rational_series,rational_series] at q
    exact_mod_cast q
  have g := convolution_reflect _ _ _ _ _ _ (sq_pos_of_pos ha) (sq_pos_of_pos ha) h h x hx
  rw [show fiveScale^2*fiveScale^2=fiveScale^4 by ring] at g
  rw [theta_gaussian K (by positivity),theta_gaussian K hx,g]
  push_cast
  ring

/-- The desk's degree-one instance, including its conductor and sign. -/
theorem rational_instance :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε=1 ∨ ε= -1) ∧
      ∀ x : ℝ, 0 < x → theta (five ℚ) (c/x) = (ε/(c:ℂ))*(x:ℂ)^2*theta (five ℚ) x := by
  have ha : 0<fiveScale := by dsimp [fiveScale]; positivity
  exact ⟨fiveScale^2,sq_pos_of_pos ha,-1,Or.inr rfl,rational_reflection⟩

/-- The desk's Gaussian instance obtained by multiplying the two rational signs. -/
theorem gaussian_instance (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K] :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε=1 ∨ ε= -1) ∧
      ∀ x : ℝ, 0 < x → theta (five K) (c/x) = (ε/(c:ℂ))*(x:ℂ)^2*theta (five K) x := by
  have ha : 0<fiveScale := by dsimp [fiveScale]; positivity
  exact ⟨fiveScale^4,pow_pos ha _,1,Or.inl rfl,fun _ hx => gaussian_reflection K hx⟩

#print axioms rational_instance
#print axioms gaussian_instance
#print axioms convolution_coefficients
#print axioms theta_gaussian
#print axioms gaussian_reflection
end BSDFiveReflection