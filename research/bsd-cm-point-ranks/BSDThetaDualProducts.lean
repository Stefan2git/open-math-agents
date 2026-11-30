import BSDThetaFiniteProducts

namespace BSDDualTheta
open MeasureTheory Real Set BSDFiveReflection
open BSDThetaProduct (kernel_nonneg kernel_bound scaled_kernel_step)

/-- The absolute coefficient sum at s = 2. -/
noncomputable def mass (a : ArithmeticFunction ℂ) (n : ℕ) : ℝ := ‖a n‖/(n:ℝ)^2

noncomputable def thetaSum (d : ℕ) (a : ArithmeticFunction ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, a n * (kernel d ((n:ℝ)*x):ℂ)

noncomputable def logConvolution (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ u : ℝ, f (exp u) * g (x/exp u)

theorem norm_summable (d : ℕ) (a : ArithmeticFunction ℂ) (ha : Summable (mass a))
    {x : ℝ} (hx : 0 < x) : Summable (fun n : ℕ => ‖a n*(kernel d ((n:ℝ)*x):ℂ)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (ha.mul_left (2/x^2))
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mass]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _ _)]
  apply (mul_le_mul_of_nonneg_left (kernel_bound d (mul_pos hn' hx)) (norm_nonneg _)).trans_eq
  unfold mass
  field_simp

private def multIndex (p : ℕ × ℕ) := p.1*p.2

theorem mass_product (a b : ArithmeticFunction ℂ) (ha : Summable (mass a))
    (hb : Summable (mass b)) : Summable (mass (a*b)) := by
  let w := fun p : ℕ × ℕ => mass a p.1*mass b p.2
  have hw : Summable w := summable_mul_of_summable_norm ha.norm hb.norm
  apply Summable.of_nonneg_of_le (fun n => by dsimp [mass]; positivity) _ (hw.hasSum.tsum_fiberwise multIndex).summable
  intro n
  by_cases hn : n=0
  · subst n
    simp only [mass,ArithmeticFunction.map_zero,norm_zero,zero_div]
    exact tsum_nonneg fun p => mul_nonneg (by dsimp [mass]; positivity) (by dsimp [mass]; positivity)
  · have same : multIndex ⁻¹' {n} = ↑n.divisorsAntidiagonal := by ext p; simp [multIndex,hn]
    rw [same,Finset.tsum_subtype' _ w]
    unfold mass
    rw [ArithmeticFunction.mul_apply]
    apply (div_le_div_of_nonneg_right (norm_sum_le _ _) (sq_nonneg (n:ℝ))).trans_eq
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p hp
    have eq : (p.1:ℝ)*p.2=n := by exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1
    rw [norm_mul,←eq,mul_pow]
    dsimp [w,mass]
    ring

private theorem regroup (a b : ArithmeticFunction ℂ) (G : ℕ → ℂ)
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
    · have same : multIndex ⁻¹' {n} = ↑n.divisorsAntidiagonal := by ext p; simp [multIndex,hn]
      rw [same,Finset.tsum_subtype' _ z,ArithmeticFunction.mul_apply,Finset.sum_mul]
      exact Finset.sum_congr rfl fun p hp => by simp [z,(Nat.mem_divisorsAntidiagonal.mp hp).1]
  have h : HasSum z (∑' p,z p) := hz.hasSum
  exact (show (∑' n : ℕ, (a*b) n*G n) = ∑' p,z p from
    (by simpa only [fiber] using (h.tsum_fiberwise multIndex).tsum_eq)).symm

/-- Fubini for complex coefficients in the actual number-field Gamma kernel. -/
theorem theta_product (d : ℕ) (a b : ArithmeticFunction ℂ) (ha : Summable (mass a))
    (hb : Summable (mass b)) {x : ℝ} (hx : 0 < x) :
    logConvolution (thetaSum 0 a) (thetaSum d b) x = thetaSum (d+1) (a*b) x := by
  let J := fun (p : ℕ × ℕ) (u : ℝ) => exp (-((p.1:ℝ)*exp u))*kernel d ((p.2:ℝ)*(x/exp u))
  let F := fun (p : ℕ × ℕ) (u : ℝ) => (a p.1*b p.2)*(J p u:ℂ)
  let G := fun n : ℕ => kernel (d+1) ((n:ℝ)*x)
  let z := fun p : ℕ × ℕ => a p.1*b p.2*(G (p.1*p.2):ℂ)
  have nonneg (p : ℕ × ℕ) (u : ℝ) : 0 ≤ J p u := mul_nonneg (exp_pos _).le (kernel_nonneg _ _)
  have term (p : ℕ × ℕ) : Integrable (F p) ∧ (∫ u, F p u)= z p ∧
      (∫ u, ‖F p u‖)=‖a p.1‖ * ‖b p.2‖ * G (p.1*p.2) := by
    rcases Nat.eq_zero_or_pos p.1 with h | h
    · simp [F,z,h]
    rcases Nat.eq_zero_or_pos p.2 with k | k
    · simp [F,z,k]
    have hm : (0:ℝ) < p.1 := by exact_mod_cast h
    have hn : (0:ℝ) < p.2 := by exact_mod_cast k
    obtain ⟨ij,ev⟩ := scaled_kernel_step d hm hn hx
    have val : (∫ u, J p u) = G (p.1*p.2) := by simpa [J,G,Nat.cast_mul] using ev
    have hreal : Integrable (J p) := ij
    have normeq (u : ℝ) : ‖F p u‖ = (‖a p.1‖ * ‖b p.2‖)*J p u := by
      simp only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg p u)]
    refine ⟨hreal.ofReal.const_mul _,?_,?_⟩
    · change (∫ u, (a p.1*b p.2)*(J p u:ℂ)) = _
      rw [integral_const_mul,integral_complex_ofReal (μ := volume) (f := J p),val]
    · simp_rw [normeq]
      rw [integral_const_mul,val]
  have normSum : Summable (fun p : ℕ × ℕ => ∫ u, ‖F p u‖) := by
    apply Summable.of_nonneg_of_le (fun p => integral_nonneg fun u => norm_nonneg _) _
      ((summable_mul_of_summable_norm ha.norm hb.norm).mul_left (2/x^2))
    rintro ⟨m,n⟩
    rw [(term _).2.2]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [mass]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [mass]
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    change ‖a m‖ * ‖b n‖ * kernel (d+1) (↑(m*n)*x) ≤ (2/x^2) * (mass a m*mass b n)
    rw [Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_left (kernel_bound (d+1) (mul_pos (mul_pos hm' hn') hx))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
    dsimp [mass]
    field_simp
  have hz : Summable z := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun p => norm_nonneg _) _ normSum
    exact fun p => (term p).2.1 ▸ norm_integral_le_integral_norm _
  have prod (u : ℝ) : thetaSum 0 a (exp u) * thetaSum d b (x/exp u) = ∑' p, F p u := by
    rw [thetaSum,thetaSum,tsum_mul_tsum_of_summable_norm (norm_summable 0 a ha (exp_pos u))
      (norm_summable d b hb (div_pos hx (exp_pos u)))]
    apply tsum_congr
    intro p
    dsimp [F,J]
    rw [kernel_zero,Complex.ofReal_mul]
    ring
  unfold logConvolution
  simp_rw [prod]
  rw [←integral_tsum_of_summable_integral_norm (fun p => (term p).1) normSum]
  simp_rw [fun p => (term p).2.1]
  exact regroup a b (fun n => (G n:ℂ)) hz

#print axioms mass_product
#print axioms theta_product
end BSDDualTheta

namespace BSDDualTheta
open MeasureTheory Real BSDFiveReflection

theorem log_reflect (F F' G G' : ℝ → ℂ) (c d : ℝ) (e f : ℂ) (hc : 0<c) (hd : 0<d)
    (hF : ∀ x : ℝ, 0<x → F (c/x) = (e/(c:ℂ))*(x:ℂ)^2*F' x)
    (hG : ∀ x : ℝ, 0<x → G (d/x) = (f/(d:ℂ))*(x:ℂ)^2*G' x)
    (x : ℝ) (hx : 0<x) :
    logConvolution F G (c*d/x) = (e*f/((c*d:ℝ):ℂ))*(x:ℂ)^2*logConvolution F' G' x := by
  let H := fun u : ℝ => F (exp u)*G ((c*d/x)/exp u)
  change (∫ u, H u) = _
  rw [← integral_sub_left_eq_self H volume (log c)]
  have trans (u : ℝ) : H (log c-u) = ((e*f/((c*d:ℝ):ℂ))*(x:ℂ)^2)*(F' (exp u)*G' (x/exp u)) := by
    dsimp [H]
    rw [exp_sub,exp_log hc]
    have eq : c*d/x/(c/exp u) = d/(x/exp u) := by field_simp
    rw [eq,hF _ (exp_pos u),hG _ (div_pos hx (exp_pos u))]
    push_cast
    have hu : (exp u:ℂ) ≠ 0 := by exact_mod_cast (exp_pos u).ne'
    field_simp
  simp_rw [trans]
  rw [integral_const_mul,logConvolution]

/-- A degree-one factor with its dual coefficients, complex root phase, and
the reflection identity for their actual exponential theta sums. -/
structure DualFactor where
  coeff : ArithmeticFunction ℂ
  dual : ArithmeticFunction ℂ
  scale : ℝ
  phase : ℂ
  positive : 0 < scale
  summable : Summable (mass coeff)
  dual_summable : Summable (mass dual)
  reflects : ∀ x : ℝ, 0<x → thetaSum 0 coeff (scale/x) = (phase/(scale:ℂ))*(x:ℂ)^2*thetaSum 0 dual x

/-- Reflection of any nonempty family, with its dual on the other side. -/
theorem finite_dual_product (n : ℕ) (F : Fin (n+1) → DualFactor) :
    Summable (mass (∏ i, (F i).coeff)) ∧ Summable (mass (∏ i, (F i).dual)) ∧ 0 < ∏ i, (F i).scale ∧
    ∀ x : ℝ, 0<x → thetaSum n (∏ i,(F i).coeff) ((∏ i,(F i).scale)/x) =
      ((∏ i,(F i).phase)/((∏ i,(F i).scale : ℝ):ℂ))*(x:ℂ)^2*thetaSum n (∏ i,(F i).dual) x := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_one (fun i => (F i).coeff), Fin.prod_univ_one (fun i => (F i).dual),
        Fin.prod_univ_one (fun i => (F i).scale), Fin.prod_univ_one (fun i => (F i).phase)]
    exact ⟨(F 0).summable,(F 0).dual_summable,(F 0).positive,(F 0).reflects⟩
  | succ n ih =>
    let T := fun i : Fin (n+1) => F i.succ
    obtain ⟨a,b,p,h⟩ := ih T
    rw [Fin.prod_univ_succ (fun i => (F i).coeff),Fin.prod_univ_succ (fun i => (F i).dual),
        Fin.prod_univ_succ (fun i => (F i).scale),Fin.prod_univ_succ (fun i => (F i).phase)]
    refine ⟨mass_product _ _ (F 0).summable a,mass_product _ _ (F 0).dual_summable b,mul_pos (F 0).positive p,?_⟩
    intro x hx
    rw [←theta_product n _ _ (F 0).summable a (div_pos (mul_pos (F 0).positive p) hx),
        ←theta_product n _ _ (F 0).dual_summable b hx]
    exact log_reflect _ _ _ _ _ _ _ _ (F 0).positive p (F 0).reflects h x hx

/-- Reciprocal root phases over a permutation give a real total sign. -/
theorem phase_sign {ι : Type*} [Fintype ι] (τ : Equiv.Perm ι) (v : ι → ℂ)
    (recip : ∀ i, v i*v (τ i)=1) : (∏ i,v i)=1 ∨ (∏ i,v i)= -1 := by
  have perm : (∏ i,v (τ i)) = ∏ i,v i := Equiv.prod_comp τ v
  have pair : (∏ i,v i)^2 = 1 := calc
    _ = (∏ i,v i)*(∏ i,v (τ i)) := by rw [perm,pow_two]
    _ = ∏ i,(v i*v (τ i)) := Finset.prod_mul_distrib.symm
    _ = 1 := by simp [recip]
  exact sq_eq_one_iff.mp pair

/-- Number-field theta reciprocity for an actual elliptic coefficient
factorization whose dual factors permute with reciprocal root phases. -/
theorem number_field_reciprocity {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K)
    (n : ℕ) (F : Fin (n+1) → DualFactor) (dim : Module.finrank ℚ K = n+1)
    (coeff : ∀ m : ℕ, (E.LFunction m : ℂ) = (∏ i,(F i).coeff) m)
    (τ : Equiv.Perm (Fin (n+1))) (dual_perm : ∀ i, (F i).dual = (F (τ i)).coeff)
    (recip : ∀ i, (F i).phase*(F (τ i)).phase=1) :
    ∃ c : ℝ, 0<c ∧ ∃ ε : ℂ, (ε=1 ∨ ε= -1) ∧ ∀ x : ℝ, 0<x →
      theta E (c/x) = (ε/(c:ℂ))*(x:ℂ)^2*theta E x := by
  have same : (∏ i,(F i).dual) = ∏ i,(F i).coeff := by
    simp_rw [dual_perm]
    exact Equiv.prod_comp τ (fun i => (F i).coeff)
  have θ (x : ℝ) : theta E x = thetaSum n (∏ i,(F i).coeff) x := by
    rw [theta,dim,Nat.add_sub_cancel,thetaSum]
    apply tsum_congr
    intro m
    rw [coeff]
  obtain ⟨_,_,pos,h⟩ := finite_dual_product n F
  refine ⟨_,pos,_,phase_sign τ _ recip,?_⟩
  intro x hx
  rw [θ,θ,h x hx,same]

#print axioms log_reflect
#print axioms finite_dual_product
#print axioms phase_sign
#print axioms number_field_reciprocity
end BSDDualTheta