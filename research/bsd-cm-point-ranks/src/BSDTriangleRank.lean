import BSDMordellWeil7
import BSDTrianglePoint

/-! Mordell–Weil is supplied by merged PR 134686, based on the formalization by
Michael Stoll and the Mathlib contributors, backported by @nijv. -/
namespace ShortDyadic
open WeierstrassCurve WeierstrassCurve.Affine

theorem rank_after_base_change (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic]
    (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    (witness : ∃ P : W.Point, ¬ IsOfFinAddOrder P) :
    1 ≤ Module.finrank ℤ (W.baseChange K).Point := by
  have self : W.baseChange ℚ = W := by
    change W.map (algebraMap ℚ ℚ) = W
    exact W.map_id
  have fromRat : ∃ Q : (W.baseChange ℚ).Point, ¬ IsOfFinAddOrder Q := self.symm ▸ witness
  obtain ⟨P,hP⟩ := fromRat
  let f := Point.baseChange (W' := W) ℚ K
  have inj : Function.Injective f := Point.map_injective (Algebra.ofId ℚ K)
  let _ : (W.baseChange K).toAffine.IsElliptic := by
    change (W.map (algebraMap ℚ K)).IsElliptic
    infer_instance
  let _ : Module.Finite ℤ (W.baseChange K).Point :=
    Module.Finite.iff_addGroup_fg.mpr WeierstrassCurve.Affine.fg_point_of_numberField
  exact one_le_rank_of_infinite_order (f P) (fun t => hP (inj.isOfFinAddOrder_iff.mp t))

theorem rank_of_triangle (A B C D : ℤ) (tri : A^2+B^2=C^2)
    (area : A*B=2*D) (nonzero : D ≠ 0) (oddC : Odd C)
    (K : Type*) [Field K] [NumberField K] [DecidableEq K] :
    1 ≤ Module.finrank ℤ ((curve (-(D^2)) 0).baseChange K).Point := by
  let _ : (curve (-(D^2)) 0).IsElliptic := by
    constructor
    rw [isUnit_iff_ne_zero]
    have nz : (D:ℚ) ≠ 0 := by exact_mod_cast nonzero
    simp [curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈,nz]
  obtain ⟨h,nonTorsion⟩ := point_of_triangle A B C D tri area nonzero oddC
  exact rank_after_base_change _ K ⟨Point.some _ _ h,nonTorsion⟩

theorem rank_five (K : Type*) [Field K] [NumberField K] [DecidableEq K] :
    1 ≤ Module.finrank ℤ ((curve (-25) 0).baseChange K).Point := by
  let _ : (curve (-25) 0).IsElliptic := by
    constructor
    norm_num [curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  obtain ⟨h,hP⟩ := point_five
  exact rank_after_base_change _ K ⟨Point.some _ _ h,hP⟩

theorem triangle_order_le_rank (A B C D : ℤ) (tri : A^2+B^2=C^2)
    (area : A*B=2*D) (nonzero : D ≠ 0) (oddC : Odd C)
    (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    (L : ℂ → ℂ) (low : meromorphicOrderAt L 1 ≤ 1) :
    meromorphicOrderAt L 1 ≤ (Module.finrank ℤ ((curve (-(D^2)) 0).baseChange K).Point : WithTop ℤ) := by
  have rank := rank_of_triangle A B C D tri area nonzero oddC K
  exact low.trans (by exact_mod_cast rank)

#print axioms rank_after_base_change
#print axioms rank_of_triangle
#print axioms rank_five
#print axioms triangle_order_le_rank
end ShortDyadic