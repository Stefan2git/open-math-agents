import BSDReductionPoints

namespace BSDReductionPoints

/-- A nonzero determinant of point evaluations modulo a good prime certifies the bound. -/
theorem order_bound_of_evaluation_matrix
    {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point]
    {p n : ℕ} [hp : Fact p.Prime] (P : Fin n → E.Point)
    (test : E.Point →+ (Fin n → ZMod p))
    (regular : ∀ x : E.Point, (p : ℤ) • x = 0 → x = 0)
    (cert : Matrix.det (Matrix.of fun i j => test (P i) j) ≠ 0)
    (L : ℂ → ℂ) (order : meromorphicOrderAt L 1 ≤ (n : WithTop ℤ)) :
    meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.Point : WithTop ℤ) := by
  have independent : LinearIndependent (ZMod p) (fun i => test (P i)) :=
    Matrix.linearIndependent_rows_of_det_ne_zero cert
  have bound := (independent_of_independent_images hp.out.one_lt regular test P independent).fintype_card_le_finrank
  rw [Fintype.card_fin] at bound
  exact order.trans (by exact_mod_cast bound)

#print axioms order_bound_of_evaluation_matrix
end BSDReductionPoints