import BSDFiveThetaReciprocity

/-! Gamma-kernel recursion in the logarithmic coordinates of the Left to Solve
number-field theta statement. The product majorant specializes the Gamma estimate
in upstream blob 9384a4374b229d9c66a45f69854c976623a2cc75, credited to
@timlantin and contributing Left to Solve authors, Apache 2.0. -/

namespace BSDThetaProduct
open BSDFiveReflection MeasureTheory Real Set

noncomputable def density (d : ℕ) (t : ℝ) (u : Fin d → ℝ) : ℝ :=
  exp (-(t*exp (-(∑ i,u i)) + ∑ i, exp (u i)))

noncomputable abbrev envelope (v : ℝ) : ℝ := exp (2*v)*exp (-exp v)

theorem density_nonneg (d : ℕ) (t : ℝ) (u : Fin d → ℝ) : 0 ≤ density d t u :=
  (exp_pos _).le

theorem density_le (d : ℕ) {t : ℝ} (ht : 0<t) (u : Fin d → ℝ) :
    density d t u ≤ (2/t^2)* ∏ i, envelope (u i) := by
  have he := exp_neg_bound (mul_pos ht (exp_pos (-(∑ i,u i))))
  have prod : ∏ i, envelope (u i) = exp (2*∑ i,u i) * exp (-(∑ i, exp (u i))) := by
    simp only [envelope,Finset.prod_mul_distrib,← Real.exp_sum,Finset.mul_sum,Finset.sum_neg_distrib]
  rw [prod,density,neg_add,Real.exp_add]
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq
  rw [Real.exp_neg (∑ i,u i),two_mul,Real.exp_add]
  field_simp

theorem density_integrable (d : ℕ) {t : ℝ} (ht : 0<t) : Integrable (density d t) := by
  have he : Integrable (fun u : Fin d → ℝ => ∏ i, envelope (u i)) :=
    Integrable.fintype_prod (f:=fun _ => envelope) fun _ => integrable_rexp_mul_exp_neg_exp (by norm_num)
  apply (he.const_mul (2/t^2)).mono'
  · exact (show Continuous (density d t) by unfold density; fun_prop).aestronglyMeasurable
  · filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg (density_nonneg d t u)]
    exact density_le d ht u

theorem kernel_nonneg (d : ℕ) (t : ℝ) : 0 ≤ kernel d t :=
  integral_nonneg (density_nonneg d t)

theorem kernel_bound (d : ℕ) {t : ℝ} (ht : 0<t) : kernel d t ≤ 2/t^2 := by
  have he : Integrable (fun u : Fin d → ℝ => ∏ i, envelope (u i)) :=
    Integrable.fintype_prod (f:=fun _ => envelope) fun _ => integrable_rexp_mul_exp_neg_exp (by norm_num)
  have b := integral_mono (density_integrable d ht) (he.const_mul (2/t^2)) (density_le d ht)
  rw [integral_const_mul,integral_fintype_prod_volume_eq_pow envelope] at b
  have eg : (∫ u : ℝ, envelope u)=1 := by
    rw [show (∫ u : ℝ, envelope u)=Real.Gamma 2 from integral_rexp_mul_exp_neg_exp (by norm_num)]
    norm_num
  change (∫ u, density d t u) ≤ 2/t^2
  simpa only [eg,one_pow,mul_one] using b

private theorem split_density (d : ℕ) (t : ℝ) (p : ℝ × (Fin d → ℝ)) :
    density (d+1) t ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm p) =
      exp (-exp p.1)*density d (t/exp p.1) p.2 := by
  obtain ⟨v,u⟩ := p
  simp only [density,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Fin.sum_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,
    Fin.zero_succAbove,cast_eq,Fin.cons_zero]
  rw [←exp_add,neg_add v _,exp_add (-v) _,exp_neg v]
  congr 1
  ring

/-- Splitting off one logarithmic variable gives the kernel as a true
multiplicative convolution, including absolute integrability of the outer integral. -/
theorem kernel_step (d : ℕ) {t : ℝ} (ht : 0<t) :
    Integrable (fun v : ℝ => exp (-exp v)*kernel d (t/exp v)) ∧
      kernel (d+1) t = ∫ v : ℝ, exp (-exp v)*kernel d (t/exp v) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm
  let f := density (d+1) t
  let g := fun p : ℝ × (Fin d → ℝ) => f (e.symm p)
  have ig : Integrable g := (mp.integrable_comp_emb e.symm.measurableEmbedding).mpr (density_integrable _ ht)
  have inner (v : ℝ) : (∫ u : Fin d → ℝ, g (v,u)) = exp (-exp v)*kernel d (t/exp v) := by
    change (∫ u : Fin d → ℝ, density (d+1) t (e.symm (v,u))) = _
    simp_rw [show ∀ u : Fin d → ℝ, density (d+1) t (e.symm (v,u)) =
      exp (-exp v)*density d (t/exp v) u from fun u => split_density d t (v,u)]
    rw [integral_const_mul]
    rfl
  constructor
  · simpa only [inner] using ig.integral_prod_left
  · change (∫ u, f u) = _
    rw [←mp.integral_comp' f]
    change (∫ p, g p ∂(volume.prod volume)) = _
    rw [integral_prod _ ig]
    simp_rw [inner]

#print axioms kernel_bound
#print axioms kernel_step
end BSDThetaProduct

namespace BSDThetaProduct
open BSDFiveReflection MeasureTheory Real Set

noncomputable def gammaSeries (d : ℕ) (b : ArithmeticFunction ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, b n * kernel d ((n:ℝ)*x)

theorem gamma_zero (b : ArithmeticFunction ℝ) (x : ℝ) : gammaSeries 0 b x = series b x := by
  unfold gammaSeries series term
  simp_rw [kernel_zero]

theorem gamma_summable (d : ℕ) (b : ArithmeticFunction ℝ) (hb : Summable (weight b)) {x : ℝ}
    (hx : 0 < x) : Summable fun n : ℕ => ‖b n*kernel d ((n:ℝ)*x)‖ := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hb.mul_left (2/x^2))
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [weight]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (kernel_nonneg _ _)]
  apply (mul_le_mul_of_nonneg_left (kernel_bound d (mul_pos hn' hx)) (abs_nonneg _)).trans_eq
  unfold weight
  field_simp

theorem scaled_kernel_step (d : ℕ) {m n x : ℝ} (hm : 0 < m) (hn : 0 < n) (hx : 0 < x) :
    let f := fun u : ℝ => exp (-(m*exp u))*kernel d (n*(x/exp u))
    Integrable f ∧ (∫ u, f u) = kernel (d+1) (m*n*x) := by
  let g := fun u : ℝ => exp (-exp u)*kernel d ((m*n*x)/exp u)
  have h := kernel_step d (mul_pos (mul_pos hm hn) hx)
  have shift (u : ℝ) : exp (-(m*exp u))*kernel d (n*(x/exp u)) = g (u+log m) := by
    dsimp [g]
    rw [exp_add,exp_log hm,mul_comm (exp u) m]
    congr 2
    field_simp
  dsimp only
  simp_rw [shift]
  exact ⟨h.1.comp_add_right _,(integral_add_right_eq_self g _).trans h.2.symm⟩

private def multIndex (p : ℕ × ℕ) := p.1*p.2

theorem weighted_product (a b : ArithmeticFunction ℝ) (ha : Summable (weight a))
    (hb : Summable (weight b)) : Summable (weight (a*b)) := by
  let w := fun p : ℕ × ℕ => weight a p.1*weight b p.2
  have hw : Summable w := summable_mul_of_summable_norm ha.norm hb.norm
  apply Summable.of_nonneg_of_le (fun n => by dsimp [weight]; positivity) _ (hw.hasSum.tsum_fiberwise multIndex).summable
  intro n
  by_cases hn : n=0
  · subst n
    simp only [weight,ArithmeticFunction.map_zero,abs_zero,zero_div]
    exact tsum_nonneg fun p => mul_nonneg (by dsimp [weight]; positivity) (by dsimp [weight]; positivity)
  · have setEq : multIndex ⁻¹' {n} = ↑n.divisorsAntidiagonal := by ext p; simp [multIndex,hn]
    rw [setEq,Finset.tsum_subtype' _ w]
    unfold weight
    rw [ArithmeticFunction.mul_apply]
    apply (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg (n:ℝ))).trans_eq
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p hp
    have eq : (p.1:ℝ)*p.2=n := by exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1
    rw [abs_mul,←eq,mul_pow]
    dsimp [w,weight]
    ring

theorem group_pairs (a b : ArithmeticFunction ℝ) (G : ℕ → ℝ)
    (hz : Summable (fun p : ℕ × ℕ => a p.1*b p.2*G (p.1*p.2))) :
    (∑' p : ℕ × ℕ, a p.1*b p.2*G (p.1*p.2)) = ∑' n : ℕ, (a*b) n*G n := by
  let z := fun p : ℕ × ℕ => a p.1*b p.2*G (p.1*p.2)
  have fiber (n : ℕ) : (∑' p : multIndex ⁻¹' {n}, z p.val) = (a*b) n*G n := by
    by_cases hn : n=0
    · subst n
      have vanish (p : multIndex ⁻¹' {0}) : z p.val=0 := by
        have h : p.val.1*p.val.2=0 := p.prop
        rcases Nat.mul_eq_zero.mp h with h | h <;> simp [z,h]
      simp [vanish]
    · have setEq : multIndex ⁻¹' {n} = ↑n.divisorsAntidiagonal := by ext p; simp [multIndex,hn]
      rw [setEq,Finset.tsum_subtype' _ z,ArithmeticFunction.mul_apply,Finset.sum_mul]
      exact Finset.sum_congr rfl fun p hp => by simp [z,(Nat.mem_divisorsAntidiagonal.mp hp).1]
  have h : HasSum z (∑' p,z p) := hz.hasSum
  exact (show (∑' n : ℕ, (a*b) n*G n) = ∑' p,z p from
    (by simpa only [fiber] using (h.tsum_fiberwise multIndex).tsum_eq)).symm

#print axioms scaled_kernel_step
#print axioms weighted_product
#print axioms group_pairs
end BSDThetaProduct

namespace BSDThetaProduct
open BSDFiveReflection MeasureTheory Real Set

/-- Absolutely convergent coefficient convolution when a degree-one exponential
theta factor is added to an arbitrary Gamma-product factor. -/
theorem gamma_product (d : ℕ) (a b : ArithmeticFunction ℝ) (ha : Summable (weight a))
    (hb : Summable (weight b)) {x : ℝ} (hx : 0 < x) :
    convolution (series a) (gammaSeries d b) x = gammaSeries (d+1) (a*b) x := by
  let J := fun (p : ℕ × ℕ) (u : ℝ) => exp (-((p.1:ℝ)*exp u))*kernel d ((p.2:ℝ)*(x/exp u))
  let F := fun (p : ℕ × ℕ) (u : ℝ) => (a p.1*b p.2)*J p u
  let G := fun n : ℕ => kernel (d+1) ((n:ℝ)*x)
  let z := fun p : ℕ × ℕ => a p.1*b p.2*G (p.1*p.2)
  have nonneg (p : ℕ × ℕ) (u : ℝ) : 0 ≤ J p u := mul_nonneg (exp_pos _).le (kernel_nonneg _ _)
  have calcTerm (p : ℕ × ℕ) : Integrable (F p) ∧ (∫ u, F p u)= z p ∧
      (∫ u, ‖F p u‖)=|a p.1| * |b p.2| * G (p.1*p.2) := by
    rcases Nat.eq_zero_or_pos p.1 with h | h
    · simp [F,z,h]
    rcases Nat.eq_zero_or_pos p.2 with k | k
    · simp [F,z,k]
    have hm : (0:ℝ) < p.1 := by exact_mod_cast h
    have hn : (0:ℝ) < p.2 := by exact_mod_cast k
    obtain ⟨ij,ev⟩ := scaled_kernel_step d hm hn hx
    have val : (∫ u, J p u) = G (p.1*p.2) := by simpa [J,G,Nat.cast_mul] using ev
    have normeq (u : ℝ) : ‖F p u‖ = (|a p.1| * |b p.2|)*J p u := by
      simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg (nonneg p u)]
    refine ⟨ij.const_mul _,?_,?_⟩
    · change (∫ u, (a p.1*b p.2)*J p u) = _
      rw [integral_const_mul,val]
    · simp_rw [normeq]
      rw [integral_const_mul,val]
  have normSum : Summable (fun p : ℕ × ℕ => ∫ u, ‖F p u‖) := by
    apply Summable.of_nonneg_of_le (fun p => integral_nonneg fun u => norm_nonneg _) _
      ((summable_mul_of_summable_norm ha.norm hb.norm).mul_left (2/x^2))
    rintro ⟨m,n⟩
    rw [(calcTerm _).2.2]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [weight]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [weight]
    have hm' : (0:ℝ)< m := by exact_mod_cast hm
    have hn' : (0:ℝ)< n := by exact_mod_cast hn
    change |a m| * |b n| * kernel (d+1) (↑(m*n)*x) ≤ (2/x^2) * (weight a m*weight b n)
    rw [Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_left (kernel_bound (d+1) (mul_pos (mul_pos hm' hn') hx))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
    dsimp [weight]
    field_simp
  have hz : Summable z := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun p => norm_nonneg _) _ normSum
    exact fun p => (calcTerm p).2.1 ▸ norm_integral_le_integral_norm _
  have prod (u : ℝ) : series a (exp u) * gammaSeries d b (x/exp u) = ∑' p, F p u := by
    rw [series,gammaSeries,tsum_mul_tsum_of_summable_norm (term_summable a ha (exp_pos u))
      (gamma_summable d b hb (div_pos hx (exp_pos u)))]
    apply tsum_congr
    intro p
    dsimp [F,J,term]
    ring
  unfold BSDFiveReflection.convolution
  simp_rw [prod]
  rw [←integral_tsum_of_summable_integral_norm (fun p => (calcTerm p).1) normSum]
  simp_rw [fun p => (calcTerm p).2.1]
  exact group_pairs a b G hz

/-- The sign and scale multiply after adjoining one degree-one factor. -/
theorem reflection_step (n : ℕ) (a b : ArithmeticFunction ℝ) (ha : Summable (weight a))
    (hb : Summable (weight b)) (c d e f : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hF : ∀ t : ℝ, 0 < t → series a (c/t) = (e/c)*t^2*series a t)
    (hG : ∀ t : ℝ, 0 < t → gammaSeries n b (d/t) = (f/d)*t^2*gammaSeries n b t)
    (x : ℝ) (hx : 0 < x) :
    gammaSeries (n+1) (a*b) (c*d/x) = (e*f/(c*d))*x^2 * gammaSeries (n+1) (a*b) x := by
  rw [←gamma_product n a b ha hb (div_pos (mul_pos hc hd) hx),←gamma_product n a b ha hb hx]
  exact convolution_reflect _ _ c d e f hc hd hF hG x hx

#print axioms gamma_product
#print axioms reflection_step
end BSDThetaProduct

namespace BSDThetaProduct
open BSDFiveReflection MeasureTheory Real

/-- A real degree-one coefficient sequence together with its verified
weight-two reflection identity in positive exponential coordinates. -/
structure Factor where
  coeff : ArithmeticFunction ℝ
  scale : ℝ
  sign : ℝ
  positive : 0 < scale
  sign_cases : sign=1 ∨ sign= -1
  summable : Summable (weight coeff)
  reflects : ∀ x : ℝ, 0 < x → series coeff (scale/x) = (sign/scale)*x^2*series coeff x

/-- Add the first factor last in this product. The list may be empty, giving
one factor and zero logarithmic integration variables. -/
def productCoeff (f : Factor) (l : List Factor) := (l.map Factor.coeff).prod*f.coeff
def productScale (f : Factor) (l : List Factor) := (l.map Factor.scale).prod*f.scale
def productSign (f : Factor) (l : List Factor) := (l.map Factor.sign).prod*f.sign

theorem finite_product (f : Factor) (l : List Factor) :
    Summable (weight (productCoeff f l)) ∧ 0 < productScale f l ∧
    (productSign f l=1 ∨ productSign f l= -1) ∧
    ∀ x : ℝ, 0 < x →
      gammaSeries l.length (productCoeff f l) (productScale f l/x) =
      (productSign f l/productScale f l)*x^2*gammaSeries l.length (productCoeff f l) x := by
  induction l with
  | nil =>
    simpa [productCoeff,productScale,productSign,gamma_zero] using
      (show Summable (weight f.coeff) ∧ 0 < f.scale ∧ (f.sign=1 ∨ f.sign= -1) ∧
        ∀ x : ℝ, 0 < x → series f.coeff (f.scale/x) = (f.sign/f.scale)*x^2*series f.coeff x from
        ⟨f.summable,f.positive,f.sign_cases,f.reflects⟩)
  | cons a l ih =>
    obtain ⟨summ,pos,sgn,reflec⟩ := ih
    have coeff : productCoeff f (a::l) = a.coeff*productCoeff f l := by simp [productCoeff,mul_assoc]
    have scale : productScale f (a::l) = a.scale*productScale f l := by simp [productScale,mul_assoc]
    have sign : productSign f (a::l) = a.sign*productSign f l := by simp [productSign,mul_assoc]
    rw [coeff,scale,sign,List.length_cons]
    refine ⟨weighted_product _ _ a.summable summ,mul_pos a.positive pos,?_,?_⟩
    · rcases a.sign_cases with h | h <;> rcases sgn with g | g <;> simp [h,g]
    · exact reflection_step _ _ _ a.summable summ _ _ _ _ a.positive pos a.reflects reflec

/-- The exact number-field theta statement when its actual elliptic Dirichlet
coefficients are a product of as many degree-one inputs as the field degree. -/
theorem number_field_product {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K)
    (f : Factor) (l : List Factor) (dim : Module.finrank ℚ K = l.length+1)
    (coeff : ∀ n : ℕ, (E.LFunction n : ℝ) = productCoeff f l n) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε=1 ∨ ε= -1) ∧ ∀ x : ℝ, 0 < x →
      theta E (c/x) = (ε/(c:ℂ))*(x:ℂ)^2*theta E x := by
  obtain ⟨_,pos,sgn,h⟩ := finite_product f l
  have θ (x : ℝ) : theta E x = (gammaSeries l.length (productCoeff f l) x:ℂ) := by
    rw [theta,dim,Nat.add_sub_cancel,gammaSeries,Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [Complex.ofReal_mul,←coeff]
    norm_cast
  refine ⟨productScale f l,pos,(productSign f l:ℂ),?_,?_⟩
  · rcases sgn with s | s <;> simp [s]
  · intro x hx
    rw [θ,θ,h x hx]
    push_cast
    rfl

/-- The elliptic coefficients from the parameter-five congruent-number curve give
a concrete input to arbitrary powers and finite products. -/
noncomputable def fiveFactor : Factor where
  coeff := rationalCoeffs
  scale := BSDCentralEstimate.fiveScale^2
  sign := -1
  positive := by dsimp [BSDCentralEstimate.fiveScale]; positivity
  sign_cases := Or.inr rfl
  summable := rat_weight
  reflects := by
    intro x hx
    have q := rational_reflection x hx
    rw [rational_series,rational_series] at q
    exact_mod_cast q

/-- All formal Dirichlet powers of the actual rational elliptic coefficient
sequence of y² = x³ − 25x satisfy the stated Gamma-kernel reflection. -/
theorem five_powers (r : ℕ) (x : ℝ) (hx : 0 < x) :
    let c := (BSDCentralEstimate.fiveScale^2)^(r+1)
    gammaSeries r (rationalCoeffs^(r+1)) (c/x) =
      ((-1:ℝ)^(r+1)/c)*x^2*gammaSeries r (rationalCoeffs^(r+1)) x := by
  have h := (finite_product fiveFactor (List.replicate r fiveFactor)).2.2.2 x hx
  simpa [productCoeff,productScale,productSign,pow_succ,fiveFactor] using h

#print axioms five_powers
#print axioms finite_product
#print axioms number_field_product
#print axioms fiveFactor
end BSDThetaProduct