import BSDGaussianCentralEstimate

/-!
# A Fricke criterion for the central orders of the parameter-five curve

The real function fiveKernel in the import is the exponentially weighted Fourier
series with the true coefficients of the rational curve y²=x³−25x.
The only unproved transformation in this criterion is
fiveKernel (1/t) = -t² fiveKernel t for t > 0.

From that hypothesis the formalization constructs an entire rational continuation,
proves its agreement on Re(s)>3/2 and its simple zero at the center, and derives
order two for any Gaussian continuation. The positive logarithmic moment needed
for the derivative was proved in the imported file. The Mellin functional-equation
and gamma machinery come from Mathlib.
-/

namespace BSDCentralEstimate
open Set MeasureTheory Real Filter Asymptotics BSDRationalCoefficients
open scoped Topology

private theorem scale_pos : 0 < fiveScale := by dsimp [fiveScale]; positivity
private noncomputable def majorant (b : ℝ) (n : ℕ) := (n:ℝ)*exp (-fiveScale*b)^n

private theorem majorant_summable {b : ℝ} (hb : 0 < b) : Summable (majorant b) := by
  have h : ‖exp (-fiveScale*b)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr scale_pos) hb
  change Summable (fun n : ℕ => (n:ℝ)*exp (-fiveScale*b)^n)
  simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 h

private theorem majorant_bound (n : ℕ) {b t : ℝ} (h : b ≤ t) :
    ‖fiveCoeff n * exp (-(fiveScale*n)*t)‖ ≤ majorant b n := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  unfold majorant
  rw [← Real.exp_nat_mul]
  apply mul_le_mul (global_size n) _ (exp_pos _).le (Nat.cast_nonneg n)
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left h (mul_nonneg scale_pos.le (Nat.cast_nonneg (α:=ℝ) n))
  linarith

theorem kernel_hasSum (t : ℝ) (ht : 0<t) :
    HasSum (fun n : ℕ => fiveCoeff n * exp (-(fiveScale*n)*t)) (fiveKernel t) :=
  ((majorant_summable ht).of_norm_bounded (fun n => majorant_bound n (le_refl t))).hasSum

theorem kernel_continuous : ContinuousOn fiveKernel (Ioi 0) := by
  intro t ht
  have hb : 0 < t/2 := by have := mem_Ioi.mp ht; linarith
  have con : ContinuousOn fiveKernel (Ioi (t/2)) :=
    continuousOn_tsum (fun n => by fun_prop) (majorant_summable hb)
      (fun n x hx => majorant_bound n (le_of_lt hx))
  exact (con.continuousAt (isOpen_Ioi.mem_nhds (by exact (show t/2<t by linarith)))).continuousWithinAt

private theorem scaled_majorant (n : ℕ) {t : ℝ} (ht : 1≤t) :
    ‖fiveCoeff n * exp (-(fiveScale*n)*t)‖ ≤ majorant (1/2) n * exp (-(fiveScale/2)*t) := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [fiveCoeff,majorant]
  · have one : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    unfold majorant
    rw [mul_assoc,←Real.exp_nat_mul,←Real.exp_add]
    apply mul_le_mul (global_size n) _ (exp_pos _).le (Nat.cast_nonneg n)
    apply Real.exp_le_exp.mpr
    have mid : ((n:ℝ)+t)/2 ≤ n*t := by
      nlinarith [mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr ht)]
    have := mul_le_mul_of_nonneg_left mid scale_pos.le
    linarith

theorem kernel_rapid (r : ℝ) : fiveKernel =O[atTop] (fun x : ℝ => x^r) := by
  apply IsBigO.trans _ (isLittleO_exp_neg_mul_rpow_atTop (half_pos scale_pos) r).isBigO
  apply isBigO_iff.mpr
  use ∑' n : ℕ, majorant (1/2) n
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have sm := (majorant_summable (by norm_num : (0:ℝ)<1/2)).mul_right (exp (-(fiveScale/2)*t))
  have sx := sm.of_norm_bounded (fun n => scaled_majorant n ht)
  change ‖∑' n : ℕ, fiveCoeff n * exp (-(fiveScale*n)*t)‖ ≤ _
  refine (norm_tsum_le_tsum_norm sx.norm).trans ?_
  have h := sx.norm.tsum_le_tsum (fun n => scaled_majorant n ht) sm
  simpa only [tsum_mul_right,Real.norm_eq_abs,abs_of_pos (exp_pos _)] using h

/-- Given only the real Fricke transformation of the actual Fourier series,
it yields a strong, self-dual Mellin pair of weight two and root number -1. -/
noncomputable def fivePair
    (fricke : ∀ t : ℝ, 0 < t → fiveKernel (1/t) = -(t^2)*fiveKernel t) : WeakFEPair ℂ where
  f t := (fiveKernel t : ℂ)
  g t := (fiveKernel t : ℂ)
  k := 2
  ε := -1
  f₀ := 0
  g₀ := 0
  hf_int := (Complex.continuous_ofReal.comp_continuousOn kernel_continuous).locallyIntegrableOn measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn kernel_continuous).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := by norm_num
  h_feq t ht := by
    rw [fricke t ht]
    simp
  hf_top r := by simpa [Asymptotics.isBigO_iff,Real.norm_eq_abs] using kernel_rapid r
  hg_top r := by simpa [Asymptotics.isBigO_iff,Real.norm_eq_abs] using kernel_rapid r

theorem strong_fivePair (fricke) : IsStrongFEPair (fivePair fricke) := ⟨rfl,rfl⟩

#print axioms kernel_rapid
#print axioms strong_fivePair
end BSDCentralEstimate

namespace BSDCentralEstimate
open Set MeasureTheory Filter Complex
open scoped Topology

variable (fricke : ∀ t : ℝ, 0 < t → fiveKernel (1/t) = -(t^2)*fiveKernel t)

private theorem split_log_moment (g : ℝ → ℂ)
    (int : IntegrableOn g (Ioi 0))
    (inv : ∀ t : ℝ, 0<t → g t⁻¹=(t:ℂ)^2*g t) (atone : g 1=0) :
    (∫ t : ℝ in Ioi 0, g t) = 2*(∫ t : ℝ in Ioi 1, g t) := by
  let A := (Ioi (1:ℝ)).indicator g
  let B (t : ℝ) := (t:ℂ)^(-2:ℤ)*A t⁻¹
  have decomposition (t : ℝ) (ht : 0<t) : g t = A t + B t := by
    rcases lt_trichotomy t 1 with h|rfl|h
    · have it : 1<t⁻¹ := (one_lt_inv₀ ht).mpr h
      simp only [A,B,Set.indicator,Set.mem_Ioi,if_neg (not_lt.mpr h.le),if_pos it,zero_add,inv t ht]
      have nz : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
      field_simp
    · simp [A,B,atone]
    · have it : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.le
      simp [A,B,Set.indicator,Set.mem_Ioi,h,not_lt.mpr it]
  have ai : IntegrableOn A (Ioi 0) := int.indicator measurableSet_Ioi
  have bi : IntegrableOn B (Ioi 0) := (int.sub ai).congr_fun (fun t ht => by
    change g t - A t = B t
    rw [decomposition t ht]; abel) measurableSet_Ioi
  have av : (∫ t : ℝ in Ioi 0, A t) = ∫ t : ℝ in Ioi 1, g t := by
    rw [show A=(Ioi 1).indicator g from rfl,integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num))]
  have bv : (∫ t : ℝ in Ioi 0, B t) = ∫ t : ℝ in Ioi 0, A t := by
    have D := mellin_comp_inv A (-1)
    simp only [mellin,neg_neg,sub_self,cpow_zero,smul_eq_mul,one_mul] at D
    rw [show (-1:ℂ)-1=((-2:ℤ):ℂ) by norm_num] at D
    simp only [Complex.cpow_intCast] at D
    exact D
  calc
    _ = ∫ t : ℝ in Ioi 0, A t + B t := setIntegral_congr_fun measurableSet_Ioi decomposition
    _ = _ := by rw [integral_add ai bi,bv,av]; ring

/-- Under the real Fricke identity the derivative of the complete Mellin
transform at the center is exactly twice its positive logarithmic moment. -/
theorem completed_derivative :
    deriv (fivePair fricke).Λ 1 = 2*(↑(∫ t : ℝ in Ioi 1, Real.log t * fiveKernel t) : ℂ) := by
  let P := fivePair fricke
  let g (t : ℝ) : ℂ := ↑(Real.log t * fiveKernel t)
  have strong := strong_fivePair fricke
  have H := mellin_hasDerivAt_of_isBigO_rpow (s:=(1:ℂ)) (a:=2) (b:=0) P.hf_int
    (strong.hf_top _) (by norm_num) (strong.hf_zero _) (by norm_num)
  have hi : IntegrableOn g (Ioi 0) := by
    simpa [MellinConvergent,g,P,fivePair,Complex.real_smul] using H.1
  have inv (t : ℝ) (ht : 0<t) : g t⁻¹ = (t:ℂ)^2*g t := by
    have F := fricke t ht
    rw [one_div] at F
    simp [g,F,Real.log_inv]
    ring
  have h0 : g 1=0 := by simp [g]
  rw [strong.Λ_eq,H.2.deriv]
  change (∫ t : ℝ in Ioi 0, (t:ℂ)^((1:ℂ)-1) • (Real.log t • P.f t)) = _
  simp only [sub_self,cpow_zero,one_smul]
  change (∫ t : ℝ in Ioi 0, Real.log t • (fiveKernel t:ℂ)) = _
  simpa [g,Complex.real_smul,← ofReal_mul,integral_complex_ofReal] using split_log_moment g hi inv h0

#print axioms completed_derivative
end BSDCentralEstimate

namespace BSDCentralEstimate
open MeasureTheory Set Complex BSDCMReduction
variable (fricke : ∀ t : ℝ, 0<t → fiveKernel (1/t) = -(t^2)*fiveKernel t)

noncomputable def normalization (s : ℂ) := (fiveScale:ℂ)^s * (Gamma s)⁻¹

noncomputable def rationalLift (s : ℂ) := normalization s * (fivePair fricke).Λ s

theorem normalization_entire : Differentiable ℂ normalization := by
  let _ : NeZero (fiveScale:ℂ) := ⟨ofReal_ne_zero.mpr (by dsimp [fiveScale]; positivity)⟩
  exact (differentiable_const_cpow_of_neZero _).mul differentiable_one_div_Gamma

theorem rationalLift_entire : Differentiable ℂ (rationalLift fricke) :=
  normalization_entire.mul (strong_fivePair fricke).differentiable_Λ

theorem rationalLift_agrees (s : ℂ) (hs : 3/2 < s.re) :
    rationalLift fricke s = (five ℚ).LSeries s := by
  let A (n : ℕ) : ℂ := ((five ℚ).LFunction n : ℤ)
  let c := fiveScale
  have hc : 0<c := by dsimp [c,fiveScale]; positivity
  have sr : 0<s.re := by linarith
  have nz : s≠0 := fun h => by subst s; norm_num at sr
  have conv : Summable (LSeries.term A s) :=
    BSDResearch.LSeriesSummable_of_three_halves_lt_re (five ℚ) hs
  have rs : Summable (fun n : ℕ => ‖A n‖/(n:ℝ)^s.re) := by
    apply conv.norm.congr
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs with z
    · subst n; simp [A]
    · rfl
  have cs : Summable (fun n : ℕ => ‖A n‖/(c*(n:ℝ))^s.re) := by
    apply (rs.div_const (c^s.re)).congr
    intro n
    rw [Real.mul_rpow hc.le (Nat.cast_nonneg _)]
    ring
  have hF (t : ℝ) (ht : t ∈ Ioi 0) :
      HasSum (fun n : ℕ => A n * (Real.exp (-(c*n)*t) : ℝ)) ((fiveKernel t : ℂ)) := by
    simpa only [A,fiveCoeff,c,Complex.ofReal_mul,Complex.ofReal_intCast] using
      (Complex.hasSum_ofReal.mpr (kernel_hasSum t ht))
  have hv := hasSum_mellin (a:=A) (p:=fun n : ℕ => c*n)
    (F:=fun t => (fiveKernel t : ℂ)) (s:=s)
    (fun n => by
      rcases Nat.eq_zero_or_pos n with rfl|h
      · left; simp [A]
      · right; positivity)
    sr hF cs
  have cp : (c:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hc.ne'))
  have fac : (fun n : ℕ => Gamma s * A n / ((c*(n:ℝ):ℝ):ℂ)^s) =
      fun n => (Gamma s/(c:ℂ)^s) * LSeries.term A s n := by
    funext n
    rw [LSeries.term_of_ne_zero' nz, Complex.ofReal_mul, mul_cpow_ofReal_nonneg hc.le (Nat.cast_nonneg n)]
    push_cast
    ring
  rw [fac] at hv
  have ident := hv.tsum_eq
  rw [tsum_mul_left] at ident
  change Gamma s/(c:ℂ)^s * (five ℚ).LSeries s = mellin (fun t => (fiveKernel t:ℂ)) s at ident
  change ((c:ℂ)^s*(Gamma s)⁻¹) * (fivePair fricke).Λ s = _
  rw [(strong_fivePair fricke).Λ_eq]
  change _ * mellin (fun t => (fiveKernel t:ℂ)) s = _
  rw [← ident]
  field_simp [cp,Gamma_ne_zero_of_re_pos sr]

#print axioms rationalLift_entire
#print axioms rationalLift_agrees
end BSDCentralEstimate

namespace BSDCentralEstimate
open MeasureTheory Set Complex BSDCMReduction

variable (fricke : ∀ t : ℝ, 0 < t → fiveKernel (1/t) = -(t^2)*fiveKernel t)

include fricke

theorem rational_simple_zero : meromorphicOrderAt (rationalLift fricke) 1 = 1 := by
  let P := fivePair fricke
  have strong := strong_fivePair fricke
  have sym : P.symm.Λ = P.Λ := by
    rw [strong.symm_Λ_eq,strong.Λ_eq]
    rfl
  have z := P.functional_equation (1:ℂ)
  rw [sym] at z
  change P.Λ ((2:ℂ)-1) = (-1:ℂ) • P.Λ 1 at z
  norm_num at z
  have hzero : P.Λ 1=0 := by linear_combination (norm := ring_nf) z/2
  have deriv_ne : deriv P.Λ 1 ≠ 0 := by
    rw [completed_derivative]
    exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr fiveKernel_positive_log_moment.ne')
  have a := strong.differentiable_Λ.analyticAt (1:ℂ)
  have val := a.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero deriv_ne
  change meromorphicOrderAt (normalization*P.Λ) 1 = 1
  rw [meromorphicOrderAt_mul_of_ne_zero (normalization_entire.analyticAt 1)
    (by simp [normalization,fiveScale]), a.meromorphicOrderAt_eq,val]
  norm_num

/-- The real Fricke identity alone implies analytic order two over ℚ(i)
for every continuation agreeing with the Gaussian elliptic Dirichlet series. -/
theorem gaussian_order_of_fricke (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    (G : ℂ → ℂ) (hg : Meromorphic G ∧ ∀ z : ℂ, 3/2 < z.re → G z = (five K).LSeries z) :
    meromorphicOrderAt G 1 = 2 := by
  have hq : Meromorphic (rationalLift fricke) := fun z =>
    ((rationalLift_entire fricke).analyticAt z).meromorphicAt
  rw [BSDGaussianGlobal.order_double K _ G ⟨hq,rationalLift_agrees fricke⟩ hg 1,
    rational_simple_zero fricke,mul_one]

#print axioms rational_simple_zero
#print axioms gaussian_order_of_fricke
end BSDCentralEstimate

namespace BSDCentralEstimate
open BSDCMReduction
/-- The real transformation of fiveKernel implies the concrete weak BSD
inequality over the fourth cyclotomic field for every Gaussian continuation. -/
theorem gaussian_rank_of_fricke [DecidableEq (CyclotomicField 4 ℚ)]
    (fricke : ∀ t : ℝ, 0 < t → fiveKernel (1/t) = -(t^2)*fiveKernel t)
    (G : ℂ → ℂ)
    (hg : Meromorphic G ∧ ∀ z : ℂ, 3/2 < z.re → G z = (five (CyclotomicField 4 ℚ)).LSeries z) :
    meromorphicOrderAt G 1 ≤ (Module.finrank ℤ (five (CyclotomicField 4 ℚ)).toAffine.Point : WithTop ℤ) :=
  BSDGaussianGlobal.gaussian_five_rank_criterion (rationalLift fricke) G
    ⟨fun z => ((rationalLift_entire fricke).analyticAt z).meromorphicAt, rationalLift_agrees fricke⟩
    hg (rational_simple_zero fricke).le
#print axioms gaussian_rank_of_fricke
end BSDCentralEstimate
