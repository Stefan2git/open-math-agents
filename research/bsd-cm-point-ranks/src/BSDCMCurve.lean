import BSDMordellWeil5

namespace BSDComplexMultiplication
open WeierstrassCurve WeierstrassCurve.Affine

/-- The order-four automorphism on a short curve with constant coefficient zero. -/
theorem square_neg_on_curve {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (h1 : W.a₁=0) (h2 : W.a₂=0) (h3 : W.a₃=0) (h6 : W.a₆=0)
    (i : K) (hi : i^2 = -1) :
    ∃ J : W.toAffine.Point →+ W.toAffine.Point, ∀ P, J (J P) = -P := by
  have ni : i≠0 := by rintro rfl; simp at hi
  let C : VariableChange K := ⟨Units.mk0 i ni,0,0,0⟩
  have fourth : i^4=1 := by calc
    i^4 = (i^2)^2 := by ring
    _ = 1 := by simp [hi]
  have IFour : i⁻¹^4=1 := by rw [inv_pow,fourth,inv_one]
  have cube : i^3 = -i := by rw [pow_succ,hi]; ring
  have fix : C • W = W := by
    ext <;> simp [variableChange_def,C,h1,h2,h3,h6,IFour]
  let e := (Point.equivOfEq fix.symm).trans (Point.equivVariableChange W C)
  refine ⟨e.toAddMonoidHom,?_⟩
  intro P
  cases P with
  | zero => change e (e 0) = -0; simp
  | some x y h =>
    change Point.equivVariableChange W C (Point.equivOfEq fix.symm
      (Point.equivVariableChange W C (Point.equivOfEq fix.symm (Point.some x y h)))) =
      -(Point.some x y h)
    rw [Point.equivOfEq_some,Point.equivVariableChange_some,Point.equivOfEq_some,
      Point.equivVariableChange_some,Point.neg_some]
    simp only [Point.some.injEq,C,Units.val_mk0,hi,cube,zero_mul,mul_zero,add_zero,
      negY,h1,h3,sub_zero]
    constructor
    · ring
    · linear_combination (norm := ring) y*hi

#print axioms square_neg_on_curve
end BSDComplexMultiplication