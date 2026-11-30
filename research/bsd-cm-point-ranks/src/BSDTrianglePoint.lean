import BSDShortOrder

namespace ShortDyadic
open WeierstrassCurve WeierstrassCurve.Affine

private theorem congruent_elliptic (D : ℤ) (hn : D ≠ 0) :
    (curve (-(D^2)) 0).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  have nz : (D:ℚ) ≠ 0 := by exact_mod_cast hn
  simp [curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈,nz]

/-- A right triangle with odd integral hypotenuse provides an explicit infinite-order
point on the congruent-number curve of its area. -/
theorem point_of_triangle (A B C D : ℤ) (tri : A^2+B^2=C^2)
    (area : A*B=2*D) (nonzero : D ≠ 0) (oddC : Odd C) :
    ∃ h : (curve (-(D^2)) 0).Nonsingular ((C:ℚ)^2/4)
          ((C:ℚ)*((A:ℚ)^2-(B:ℚ)^2)/8),
      ¬ IsOfFinAddOrder (Point.some _ _ h) := by
  let _ := congruent_elliptic D nonzero
  have eqC : (A:ℚ)^2+(B:ℚ)^2=(C:ℚ)^2 := by exact_mod_cast tri
  have eqD : (A:ℚ)*(B:ℚ)=2*(D:ℚ) := by exact_mod_cast area
  have h : (curve (-(D^2)) 0).Nonsingular ((C:ℚ)^2/4) ((C:ℚ)*((A:ℚ)^2-(B:ℚ)^2)/8) := by
    apply equation_iff_nonsingular.mp
    simp only [equation_iff,curve,Int.cast_zero,Int.cast_neg,Int.cast_pow,zero_mul,
      add_zero]
    have cd : (D:ℚ) = (A:ℚ)*B/2 := by linarith
    rw [cd]
    ring_nf
    linear_combination (norm := ring) ((C:ℚ)^2/64)*((A:ℚ)^2+(B:ℚ)^2+(C:ℚ)^2)*eqC
  have cn : C≠0 := by intro z; simp [z] at oddC
  have cq : (C:ℚ)≠0 := by exact_mod_cast cn
  have vC : padicValRat 2 (C:ℚ)=0 := by
    rw [padicValRat.of_int,Nat.cast_eq_zero]
    apply padicValInt.eq_zero_of_not_dvd
    rcases oddC with ⟨j,hj⟩
    rintro ⟨k,hk⟩
    omega
  have vx : padicValRat 2 ((C:ℚ)^2/4) = -2 := by
    rw [padicValRat.div (pow_ne_zero 2 cq) (by norm_num),padicValRat.pow,vC]
    have : padicValRat 2 (4:ℚ)=2 := by decide +kernel
    omega
  exact ⟨h,infinite_order h (by omega)⟩

/-- A point on y²=x³−25x whose doubled points have distinct x-coordinate valuations. -/
theorem point_five :
    ∃ h : (curve (-25) 0).Nonsingular (25/4) (75/8),
      ¬ IsOfFinAddOrder (Point.some _ _ h) := by
  have h : (curve (-25) 0).Nonsingular (25/4) (75/8) := by
    norm_num [nonsingular_iff,equation_iff,curve]
  exact ⟨h,infinite_order h (by decide +kernel)⟩

#print axioms point_of_triangle
#print axioms point_five
end ShortDyadic