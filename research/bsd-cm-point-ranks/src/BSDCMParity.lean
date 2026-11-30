import Mathlib

namespace BSDComplexMultiplication

/-- On the free quotient modulo torsion, the determinant of J squared equals
(-1)^rank. A nonnegative integer square excludes odd rank. -/
theorem even_rank_of_square_neg {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (J : A →+ A) (sqJ : ∀ x, J (J x) = -x) : Even (Module.finrank ℤ A) := by
  let T := Submodule.torsion ℤ A
  let f : A →ₗ[ℤ] A := J.toIntLinearMap
  have stable : T ≤ T.comap f := by
    intro x hx
    obtain ⟨m,hm⟩ := (Submodule.mem_torsion_iff (R:=ℤ) x).mp hx
    refine (Submodule.mem_torsion_iff (R:=ℤ) (f x)).mpr ⟨m,?_⟩
    change (m:ℤ) • x = 0 at hm
    change (m:ℤ) • f x = 0
    rw [←f.map_smul,hm,map_zero]
  let j := T.mapQ T f stable
  have jsq : j.comp j = (-1:ℤ) • (LinearMap.id : (A ⧸ T) →ₗ[ℤ] (A ⧸ T)) := by
    apply LinearMap.ext
    intro q
    obtain ⟨x,rfl⟩ := T.mkQ_surjective q
    change T.mkQ (J (J x)) = (-1:ℤ) • T.mkQ x
    simp [sqJ]
  have eq := congrArg LinearMap.det jsq
  rw [LinearMap.det_comp,LinearMap.det_smul,LinearMap.det_id,mul_one] at eq
  have r : Module.finrank ℤ (A ⧸ T) = Module.finrank ℤ A :=
    finrank_quotient_eq_of_le_torsion (le_refl T)
  rw [r] at eq
  by_contra no
  have odd := Nat.not_even_iff_odd.mp no
  rw [odd.neg_one_pow] at eq
  nlinarith [sq_nonneg (LinearMap.det j)]

#print axioms even_rank_of_square_neg
end BSDComplexMultiplication