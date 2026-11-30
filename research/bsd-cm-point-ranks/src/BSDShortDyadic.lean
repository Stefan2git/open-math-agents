import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic

namespace ShortDyadic
open WeierstrassCurve WeierstrassCurve.Affine

def curve (a b : ℤ) : WeierstrassCurve.Affine ℚ := ⟨0,0,0,a,b⟩

private theorem vadd {u v : ℚ} (hu : u ≠ 0)
    (lt : padicValRat 2 u < padicValRat 2 v) :
    u+v ≠ 0 ∧ padicValRat 2 (u+v) = padicValRat 2 u := by
  have nz : u+v ≠ 0 := by
    intro z
    have eq : u = -v := by linarith
    rw [eq,padicValRat.neg] at lt
    exact lt_irrefl _ lt
  refine ⟨nz, ?_⟩
  by_cases hv : v=0
  · simp [hv]
  · exact padicValRat.add_eq_of_lt nz hu hv lt

private theorem vint (z : ℤ) : 0 ≤ padicValRat 2 (z : ℚ) := by
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _

private theorem twice_coordinate {a b : ℤ} {x y : ℚ}
    (eq : y^2 = x^3 + (a:ℚ)*x + (b:ℚ)) (neg : padicValRat 2 x < 0) :
    y ≠ 0 ∧ padicValRat 2 (((3*x^2+(a:ℚ))/(2*y))^2-2*x) = padicValRat 2 x-2 := by
  have xn : x ≠ 0 := by rintro rfl; simp at neg
  have two : padicValRat 2 (2:ℚ)=1 := by decide +kernel
  have three : padicValRat 2 (3:ℚ)=0 := by decide +kernel
  have ax : padicValRat 2 x ≤ padicValRat 2 ((a:ℚ)*x) := by
    by_cases ha : (a:ℚ)=0
    · simpa [ha] using neg.le
    · rw [padicValRat.mul ha xn]
      linarith [vint a]
  obtain ⟨nz1, val1⟩ := vadd (pow_ne_zero 3 xn)
    (show padicValRat 2 (x^3) < padicValRat 2 ((a:ℚ)*x) by
      rw [padicValRat.pow]; norm_num; omega)
  obtain ⟨nz2, val2⟩ := vadd nz1
    (show padicValRat 2 (x^3+(a:ℚ)*x) < padicValRat 2 (b:ℚ) by
      rw [val1,padicValRat.pow]; norm_num; linarith [vint b])
  have yn : y ≠ 0 := by
    intro z
    exact nz2 (by rw [←eq,z]; norm_num)
  have vy := congrArg (padicValRat 2) eq
  rw [val2,val1,padicValRat.pow,padicValRat.pow] at vy
  have threeX : padicValRat 2 (3*x^2) = 2*padicValRat 2 x := by
    rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 xn),three,padicValRat.pow]; norm_num
  obtain ⟨numN,numV⟩ := vadd (mul_ne_zero (by norm_num : (3:ℚ)≠0) (pow_ne_zero 2 xn))
    (show padicValRat 2 (3*x^2) < padicValRat 2 (a:ℚ) by rw [threeX]; linarith [vint a])
  have denN := mul_ne_zero (by norm_num : (2:ℚ)≠0) yn
  have slope := padicValRat.div (p:=2) numN denN
  rw [numV,threeX,padicValRat.mul (by norm_num) yn,two] at slope
  have vline : padicValRat 2 (((3*x^2+(a:ℚ))/(2*y))^2) = padicValRat 2 x - 2 := by
    rw [padicValRat.pow]; norm_num at vy ⊢; linarith
  have vx2 : padicValRat 2 (-(2*x)) = 1+padicValRat 2 x := by
    rw [padicValRat.neg,padicValRat.mul (by norm_num) xn,two]
  have moved := vadd (pow_ne_zero 2 (div_ne_zero numN denN))
    (show padicValRat 2 (((3*x^2+(a:ℚ))/(2*y))^2) < padicValRat 2 (-(2*x)) by
      rw [vline,vx2]; omega)
  exact ⟨yn,by simpa only [sub_eq_add_neg] using moved.2.trans vline⟩

theorem double_x {a b : ℤ} {x y : ℚ} (h : (curve a b).Nonsingular x y)
    (hx : padicValRat 2 x < 0) :
    ∃ u v : ℚ, ∃ h' : (curve a b).Nonsingular u v,
      2 • (Point.some x y h) = Point.some u v h' ∧
      padicValRat 2 u = padicValRat 2 x - 2 := by
  have eq : y^2=x^3+(a:ℚ)*x+(b:ℚ) := by
    simpa [equation_iff,curve] using h.1
  obtain ⟨yn,hval⟩ := twice_coordinate eq hx
  have notneg : y ≠ (curve a b).negY x y := by
    simp only [curve,negY,zero_mul,sub_zero]
    intro hy
    exact yn (by linarith)
  rw [two_nsmul,Point.add_self_of_Y_ne notneg]
  refine ⟨_,_,_,rfl,?_⟩
  rw [addX, slope_of_Y_ne rfl notneg]
  simp only [curve,negY,zero_mul,add_zero,zero_add,sub_zero,sub_neg_eq_add,←two_mul y]
  convert hval using 2 <;> ring

#print axioms double_x
end ShortDyadic