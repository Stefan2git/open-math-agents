import BSDCMParity
import BSDCMCurve
import BSDTriangleRank
import BSDReductionSaturation
import BSDEvaluationMatrix

namespace BSDComplexMultiplication
open WeierstrassCurve WeierstrassCurve.Affine ShortDyadic

theorem even_rank_CM {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (h1 : W.a₁=0) (h2 : W.a₂=0) (h3 : W.a₃=0) (h6 : W.a₆=0)
    (i : K) (hi : i^2 = -1) :
    Even (Module.finrank ℤ W.toAffine.Point) := by
  let _ : Module.Finite ℤ W.toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr WeierstrassCurve.Affine.fg_point_of_numberField
  obtain ⟨J,jsq⟩ := square_neg_on_curve W h1 h2 h3 h6 i hi
  exact even_rank_of_square_neg J jsq

theorem even_rank_congruent (D : ℤ) (nonzero : D≠0) (K : Type*) [Field K]
    [NumberField K] [DecidableEq K] (i : K) (hi : i^2 = -1) :
    Even (Module.finrank ℤ ((curve (-(D^2)) 0).baseChange K).Point) := by
  let W := curve (-(D^2)) 0
  let _ : W.IsElliptic := by
    constructor
    rw [isUnit_iff_ne_zero]
    have nz : (D:ℚ) ≠ 0 := by exact_mod_cast nonzero
    simp [W,curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈,nz]
  let E := W.map (algebraMap ℚ K)
  apply even_rank_CM E _ _ _ _ i hi <;> simp [E,W,curve,WeierstrassCurve.map]

theorem two_le_rank_of_triangle (A B C D : ℤ) (tri : A^2+B^2=C^2)
    (area : A*B=2*D) (nonzero : D ≠ 0) (oddC : Odd C)
    (K : Type*) [Field K] [NumberField K] [DecidableEq K] (i : K) (hi : i^2 = -1) :
    2 ≤ Module.finrank ℤ ((curve (-(D^2)) 0).baseChange K).Point := by
  have lower := rank_of_triangle A B C D tri area nonzero oddC K
  obtain ⟨k,even⟩ := even_rank_congruent D nonzero K i hi
  omega

theorem triangle_order_two (A B C D : ℤ) (tri : A^2+B^2=C^2)
    (area : A*B=2*D) (nonzero : D ≠ 0) (oddC : Odd C)
    (K : Type*) [Field K] [NumberField K] [DecidableEq K] (i : K) (hi : i^2 = -1)
    (L : ℂ → ℂ) (order : meromorphicOrderAt L 1 ≤ 2) :
    meromorphicOrderAt L 1 ≤ (Module.finrank ℤ ((curve (-(D^2)) 0).baseChange K).Point : WithTop ℤ) := by
  exact order.trans (by exact_mod_cast two_le_rank_of_triangle A B C D tri area nonzero oddC K i hi)

private theorem gaussianUnit :
    ∃ i : CyclotomicField 4 ℚ, i^2 = -1 := by
  let K := CyclotomicField 4 ℚ
  let _ : NeZero ((4:ℕ):ℚ) := ⟨by norm_num⟩
  let _ : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  let i := IsCyclotomicExtension.zeta 4 ℚ K
  have prim : IsPrimitiveRoot i 4 := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have ne : i^2 ≠ 1 := prim.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have e : (i^2)^2=1 := by rw [← pow_mul]; exact prim.pow_eq_one
  exact ⟨i,(sq_eq_one_iff.mp e).resolve_left ne⟩

theorem gaussian_rank_five [DecidableEq (CyclotomicField 4 ℚ)] :
    2 ≤ Module.finrank ℤ ((curve (-25) 0).baseChange (CyclotomicField 4 ℚ)).Point := by
  obtain ⟨i,hi⟩ := gaussianUnit
  obtain ⟨k,even⟩ := even_rank_congruent 5 (by decide) _ i hi
  have bound := rank_five (CyclotomicField 4 ℚ)
  change Module.finrank ℤ ((curve (-25) 0).baseChange (CyclotomicField 4 ℚ)).Point = k+k at even
  omega

#print axioms even_rank_CM
#print axioms two_le_rank_of_triangle
#print axioms triangle_order_two
#print axioms gaussian_rank_five
end BSDComplexMultiplication