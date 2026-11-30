import BSDFiveCentralOrders

/-! Gaussian base change for rational curves y² = x³ + ax. The Mordell–Weil input
is Michael Stoll and mathlib contributors' proof, backported by @nijv. -/

namespace BSDGaussianRank

theorem rank_le_of_two_comp {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module.Finite ℤ B]
    (f : A →+ B) (g : B →+ A) (h : ∀ x, g (f x) = x+x) :
    Module.finrank ℤ A ≤ Module.finrank ℤ B := by
  let F := f.toIntLinearMap
  have hk : LinearMap.ker F ≤ Submodule.torsion ℤ A := by
    intro x hx
    have hz : f x = 0 := hx
    apply (Submodule.mem_torsion_iff (R := ℤ) x).mpr
    refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by decide : (2:ℤ) ≠ 0)⟩, ?_⟩
    change (2:ℤ) • x = 0
    rw [two_zsmul,← h,hz,map_zero]
  calc
    _ = Module.finrank ℤ (A ⧸ LinearMap.ker F) := (finrank_quotient_eq_of_le_torsion hk).symm
    _ = Module.finrank ℤ (LinearMap.range F) := F.quotKerEquivRange.finrank_eq
    _ ≤ _ := Submodule.finrank_le _

theorem product_rank (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    Module.finrank ℤ (A × A) = 2 * Module.finrank ℤ A := by
  let U := Submodule.torsion ℤ A
  let f := U.mkQ.prodMap U.mkQ
  have sur : Function.Surjective f := by
    rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := U.mkQ_surjective x
    obtain ⟨b,rfl⟩ := U.mkQ_surjective y
    exact ⟨(a,b),rfl⟩
  have hk : f.ker ≤ Submodule.torsion ℤ (A × A) := by
    rintro ⟨a,b⟩ h
    have eq : (U.mkQ a,U.mkQ b) = (0,0) := h
    have h₁ := Submodule.Quotient.mk_eq_zero (p := U) |>.mp (congrArg Prod.fst eq)
    have h₂ := Submodule.Quotient.mk_eq_zero (p := U) |>.mp (congrArg Prod.snd eq)
    obtain ⟨c,hc⟩ := (Submodule.mem_torsion_iff (R:=ℤ) a).mp h₁
    obtain ⟨d,hd⟩ := (Submodule.mem_torsion_iff (R:=ℤ) b).mp h₂
    change (c : ℤ) • a = 0 at hc
    change (d : ℤ) • b = 0 at hd
    apply (Submodule.mem_torsion_iff (R:=ℤ) (a,b)).mpr
    refine ⟨c*d,Prod.ext ?_ ?_⟩
    · change ((c:ℤ)*(d:ℤ)) • a = 0
      rw [mul_comm,mul_smul,hc,smul_zero]
    · change ((c:ℤ)*(d:ℤ)) • b = 0
      rw [mul_smul,hd,smul_zero]
  calc
    _ = Module.finrank ℤ ((A × A) ⧸ f.ker) := (finrank_quotient_eq_of_le_torsion hk).symm
    _ = Module.finrank ℤ ((A ⧸ U) × (A ⧸ U)) := (f.quotKerEquivOfSurjective sur).finrank_eq
    _ = _ := by rw [Module.finrank_prod, finrank_quotient_eq_of_le_torsion (le_refl U), two_mul]

/-- Rank doubling for two anti-commuting symmetries and descent of fixed points. -/
theorem rank_double {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] [Module.Finite ℤ B] (ι : A →+ B) (inj : Function.Injective ι)
    (τ J : B →+ B) (invol : ∀ x, τ (τ x) = x) (complex : ∀ x, J (J x) = -x)
    (anti : ∀ x, τ (J x) = -J (τ x)) (fix : ∀ x, τ x=x ↔ ∃ a, ι a=x) :
    Module.finrank ℤ B = 2 * Module.finrank ℤ A := by
  classical
  have existsTrace (x : B) : ∃ a, ι a = x + τ x :=
    (fix _).mp (by rw [map_add,invol,add_comm])
  let D : B →+ A := {
    toFun := fun x => (existsTrace x).choose
    map_zero' := inj (by rw [(existsTrace 0).choose_spec,map_zero,map_zero,add_zero])
    map_add' := fun x y => inj (by rw [(existsTrace (x+y)).choose_spec,map_add ι,
      (existsTrace x).choose_spec,(existsTrace y).choose_spec,map_add]; abel) }
  have trace (x : B) : ι (D x) = x + τ x := (existsTrace x).choose_spec
  have fixed (a : A) : τ (ι a) = ι a := (fix _).mpr ⟨a,rfl⟩
  have onA (a : A) : D (ι a) = a+a := inj (by rw [trace,fixed,map_add])
  have onJA (a : A) : D (J (ι a)) = 0 := inj (by rw [trace,anti,fixed,map_zero,add_neg_cancel])
  let S : A × A →+ B := {
    toFun := fun p => ι p.1 + J (ι p.2)
    map_zero' := by simp
    map_add' := by intro p q; simp; abel }
  let T : B →+ A × A := {
    toFun := fun x => (D x, -D (J x))
    map_zero' := by simp
    map_add' := by intro x y; simp [Prod.ext_iff]; abel }
  have st (x : B) : S (T x) = x+x := by
    change ι (D x) + J (ι (-D (J x))) = _
    rw [map_neg,trace,trace,anti,map_neg,map_add,map_neg,complex,complex]
    abel
  have ts (p : A × A) : T (S p) = p+p := by
    apply Prod.ext
    · change D (ι p.1 + J (ι p.2)) = p.1+p.1
      rw [map_add,onA,onJA,add_zero]
    · change -D (J (ι p.1 + J (ι p.2))) = p.2+p.2
      rw [map_add,complex,map_add,map_neg,onJA,onA]
      abel
  have he := le_antisymm (rank_le_of_two_comp T S st) (rank_le_of_two_comp S T ts)
  exact he.trans (product_rank A)

#print axioms rank_double
end BSDGaussianRank


namespace BSDGaussianRank

theorem gaussian_conjugation (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K] :
    ∃ (i : K) (τ : K ≃ₐ[ℚ] K), i^2 = -1 ∧ τ i = -i ∧ (∀ x, τ (τ x) = x) ∧
      (∀ x, τ x = x ↔ ∃ a : ℚ, algebraMap ℚ K a=x) := by
  let _ : NeZero ((4:ℕ):ℚ) := ⟨by norm_num⟩
  let _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {4} ℚ K
  let i := IsCyclotomicExtension.zeta 4 ℚ K
  have prim : IsPrimitiveRoot i 4 := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have hi : i^2 = -1 := (sq_eq_one_iff.mp
    (show (i^2)^2 = 1 by rw [←pow_mul]; exact prim.pow_eq_one)).resolve_left
      (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have hnon : i ≠ 0 := by rintro h; rw [h] at hi; simp at hi
  have hinv : i⁻¹ = -i := by
    apply (inv_eq_iff_eq_inv).mpr
    field_simp [hnon]
    linear_combination hi
  let irr := Polynomial.cyclotomic.irreducible_rat (show 0 < 4 by decide)
  let τ := IsCyclotomicExtension.fromZetaAut (K := ℚ) prim.inv irr
  have hτ : τ i = -i := (IsCyclotomicExtension.fromZetaAut_spec prim.inv irr).trans hinv
  have ext (f g : K ≃ₐ[ℚ] K) (h : f i = g i) : f=g := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply (prim.powerBasis ℚ).algHom_ext
    simpa only [IsPrimitiveRoot.powerBasis_gen,AlgEquiv.coe_toAlgHom] using h
  have inv2 : τ.trans τ = AlgEquiv.refl := by
    apply ext
    change τ (τ i) = i
    rw [hτ,map_neg,hτ,neg_neg]
  have all (f : K ≃ₐ[ℚ] K) : f = AlgEquiv.refl ∨ f = τ := by
    have h : (f i)^2 = i^2 := by rw [←map_pow,hi,map_neg,map_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact Or.inl (ext _ _ h)
    · exact Or.inr (ext _ _ (h.trans hτ.symm))
  refine ⟨i,τ,hi,hτ,fun x => DFunLike.congr_fun inv2 x,fun x => ?_⟩
  constructor
  · intro hx
    apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
    intro f
    rcases all f with rfl | rfl
    · rfl
    · exact hx
  · rintro ⟨a,rfl⟩
    exact τ.commutes a

#print axioms gaussian_conjugation
end BSDGaussianRank


namespace BSDGaussianRank
open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]
variable (W : WeierstrassCurve.Affine ℚ)

theorem point_descent (τ : K ≃ₐ[ℚ] K) (ht : ∀ x, τ x=x ↔ ∃ a : ℚ, algebraMap ℚ K a=x)
    (P : (W.baseChange K).Point) :
    Point.map τ.toAlgHom P = P ↔ ∃ Q : (W.baseChange ℚ).Point, Point.baseChange ℚ K Q = P := by
  constructor
  · intro h
    cases P with
    | zero => exact ⟨0,rfl⟩
    | some x y hf =>
      have hxy := Point.some.inj h
      obtain ⟨a,rfl⟩ := (ht x).mp hxy.1
      obtain ⟨b,rfl⟩ := (ht y).mp hxy.2
      have hq : (W.baseChange ℚ).Nonsingular a b :=
        (W.baseChange_nonsingular (Algebra.ofId ℚ K).injective a b).mp hf
      exact ⟨Point.some a b hq,rfl⟩
  · rintro ⟨Q,rfl⟩
    exact Point.map_baseChange τ.toAlgHom Q

theorem point_involution (τ : K ≃ₐ[ℚ] K) (ht : ∀ x, τ (τ x) = x)
    (P : (W.baseChange K).Point) : Point.map τ.toAlgHom (Point.map τ.toAlgHom P) = P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [Point.map_some, Point.some.injEq, AlgEquiv.coe_toAlgHom]
    exact ⟨ht x,ht y⟩

theorem point_complex [W.IsElliptic] (h1 : W.a₁=0) (h2 : W.a₂=0) (h3 : W.a₃=0)
    (h6 : W.a₆=0) (i : K) (hi : i^2 = -1) (τ : K ≃ₐ[ℚ] K) (ht : τ i = -i) :
    ∃ J : (W.baseChange K).Point →+ (W.baseChange K).Point,
    (∀ P, J (J P) = -P) ∧ (∀ P, Point.map τ.toAlgHom (J P) = -J (Point.map τ.toAlgHom P)) := by
  let V := W.baseChange K
  let _ : V.IsElliptic := by
    change (W.map (algebraMap ℚ K)).IsElliptic
    infer_instance
  have v1 : V.a₁=0 := by simp [V,WeierstrassCurve.baseChange, h1]
  have v2 : V.a₂=0 := by simp [V,WeierstrassCurve.baseChange, h2]
  have v3 : V.a₃=0 := by simp [V,WeierstrassCurve.baseChange, h3]
  have v6 : V.a₆=0 := by simp [V,WeierstrassCurve.baseChange, h6]
  have w1 : (W.baseChange K).a₁=0 := v1
  have w3 : (W.baseChange K).a₃=0 := v3
  have ni : i≠0 := by rintro rfl; simp at hi
  let C : VariableChange K := ⟨Units.mk0 i ni,0,0,0⟩
  have fourth : i^4=1 := by calc
    i^4 = (i^2)^2 := by ring
    _ = 1 := by simp [hi]
  have IFour : i⁻¹^4=1 := by rw [inv_pow,fourth,inv_one]
  have cube : i^3 = -i := by rw [pow_succ,hi]; ring
  have fix : C • V = V := by
    ext <;> simp [variableChange_def,C,v1,v2,v3,v6,IFour]
  let e := (Point.equivOfEq fix.symm).trans (Point.equivVariableChange V C)
  refine ⟨e.toAddMonoidHom,?_,?_⟩
  · intro P
    cases P with
    | zero => change e (e 0) = -0; simp
    | some x y h =>
      change Point.equivVariableChange V C (Point.equivOfEq fix.symm
        (Point.equivVariableChange V C (Point.equivOfEq fix.symm (Point.some x y h)))) =
        -(Point.some x y h)
      rw [Point.equivOfEq_some,Point.equivVariableChange_some,Point.equivOfEq_some,
        Point.equivVariableChange_some,Point.neg_some]
      simp only [Point.some.injEq,C,Units.val_mk0,hi,cube,zero_mul,mul_zero,add_zero,
        negY,w1,w3,sub_zero]
      constructor
      · ring
      · linear_combination (norm := ring) y*hi
  · intro P
    cases P with
    | zero => change Point.map τ.toAlgHom (e 0) = -e (Point.map τ.toAlgHom 0); simp
    | some x y h =>
      change Point.map τ.toAlgHom (Point.equivVariableChange V C
        (Point.equivOfEq fix.symm (Point.some x y h))) =
        -Point.equivVariableChange V C (Point.equivOfEq fix.symm (Point.map τ.toAlgHom (Point.some x y h)))
      rw [Point.equivOfEq_some,Point.equivVariableChange_some,Point.map_some,Point.map_some,
        Point.equivOfEq_some,Point.equivVariableChange_some,Point.neg_some]
      simp only [Point.some.injEq,C,Units.val_mk0,hi,cube,zero_mul,mul_zero,add_zero,
        negY,v1,v3,sub_zero,map_mul,map_neg,map_one,AlgEquiv.coe_toAlgHom,ht,neg_neg]
      exact ⟨True.intro,by ring⟩

#print axioms point_descent
#print axioms point_complex
end BSDGaussianRank

namespace BSDGaussianRank
open WeierstrassCurve WeierstrassCurve.Affine

/-- For a nonsingular curve y² = x³ + ax over ℚ, extending to ℚ(i) doubles the rank. -/
theorem rank_baseChange (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic]
    (h1 : W.a₁=0) (h2 : W.a₂=0) (h3 : W.a₃=0) (h6 : W.a₆=0)
    (K : Type*) [Field K] [NumberField K] [DecidableEq K] [IsCyclotomicExtension {4} ℚ K] :
    Module.finrank ℤ (W.baseChange K).Point = 2 * Module.finrank ℤ (W.baseChange ℚ).Point := by
  let _ : (W.baseChange K).toAffine.IsElliptic := by
    change (W.map (algebraMap ℚ K)).IsElliptic
    infer_instance
  let _ : (W.baseChange ℚ).toAffine.IsElliptic := by
    change (W.map (algebraMap ℚ ℚ)).IsElliptic
    infer_instance
  let _ : Module.Finite ℤ (W.baseChange K).Point :=
    Module.Finite.iff_addGroup_fg.mpr WeierstrassCurve.Affine.fg_point_of_numberField
  let _ : Module.Finite ℤ (W.baseChange ℚ).Point :=
    Module.Finite.iff_addGroup_fg.mpr WeierstrassCurve.Affine.fg_point_of_numberField
  obtain ⟨i,τ,hi,hτ,ht,hfix⟩ := gaussian_conjugation K
  obtain ⟨J,sqJ,anti⟩ := point_complex W h1 h2 h3 h6 i hi τ hτ
  exact rank_double (Point.baseChange (W' := W) ℚ K) (Point.map_injective (Algebra.ofId ℚ K))
    (Point.map (W' := W) τ.toAlgHom) J (point_involution W τ ht) sqJ anti (point_descent W τ hfix)

#print axioms rank_baseChange
end BSDGaussianRank

namespace BSDFive
open BSDCMReduction

theorem gaussian_rank_double (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    [IsCyclotomicExtension {4} ℚ K] :
    Module.finrank ℤ (five K).toAffine.Point = 2 * Module.finrank ℤ (five ℚ).toAffine.Point := by
  let _ : (ShortDyadic.curve (-25) 0).IsElliptic := by
    constructor
    norm_num [ShortDyadic.curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  have h := BSDGaussianRank.rank_baseChange (ShortDyadic.curve (-25) 0) rfl rfl rfl rfl K
  have q := congrArg (fun E : WeierstrassCurve ℚ => Module.finrank ℤ E.toAffine.Point) (base_curve_eq ℚ)
  have k := congrArg (fun E : WeierstrassCurve K => Module.finrank ℤ E.toAffine.Point) (base_curve_eq K)
  exact k.symm.trans (h.trans (congrArg (2 * ·) q))

/-- The rational rank upper bound is the only missing implication for exact BSD
rank equality in both of these examples. -/
theorem exact_ranks_of_rational_upper_bound (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    [IsCyclotomicExtension {4} ℚ K] (upper : Module.finrank ℤ (five ℚ).toAffine.Point ≤ 1) :
    Module.finrank ℤ (five ℚ).toAffine.Point = 1 ∧ Module.finrank ℤ (five K).toAffine.Point = 2 := by
  have lower := ShortDyadic.rank_five ℚ
  rw [base_curve_eq ℚ] at lower
  have hr := Nat.le_antisymm upper lower
  exact ⟨hr,by rw [gaussian_rank_double K,hr]⟩

#print axioms gaussian_rank_double
#print axioms exact_ranks_of_rational_upper_bound
end BSDFive