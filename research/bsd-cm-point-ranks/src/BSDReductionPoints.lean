import Mathlib

/-! Lifting explicit independent reductions to integral independence.
The argument uses an additive reduction map and cancellation by one integer.
It places no finite-generation requirement on the ambient group. -/

namespace BSDReductionPoints

theorem independent_of_independent_images {ι A B : Type*}
    [AddCommGroup A] [AddCommGroup B] {p : ℕ} [Module (ZMod p) B]
    (hp : 1 < p) (regular : ∀ x : A, (p : ℤ) • x = 0 → x = 0)
    (f : A →+ B) (points : ι → A)
    (indep : LinearIndependent (ZMod p) (fun i => f (points i))) :
    LinearIndependent ℤ points := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c rel i hi
  have divisible (b : ι → ℤ) (hr : ∑ j ∈ s, b j • points j = 0) :
      ∀ j ∈ s, (p : ℤ) ∣ b j := by
    have reduced : ∑ j ∈ s, ((b j : ℤ) : ZMod p) • f (points j) = 0 := by
      simpa only [map_sum, map_zsmul, map_zero, Int.cast_smul_eq_zsmul] using congrArg f hr
    intro j hj
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (linearIndependent_iff'.mp indep s (fun j => (b j : ZMod p)) reduced j hj)
  generalize hk : (c i).natAbs = k
  induction k using Nat.strong_induction_on generalizing c with
  | h k ih =>
    by_contra nz
    have coeff (j : ι) : ∃ v : ℤ, j ∈ s → c j = (p : ℤ) * v := by
      by_cases hj : j ∈ s
      · obtain ⟨v, hv⟩ := divisible c rel j hj
        exact ⟨v, fun _ => hv⟩
      · exact ⟨0, fun hj' => (hj hj').elim⟩
    choose d hd using coeff
    have smallerRel : ∑ j ∈ s, d j • points j = 0 := by
      apply regular
      rw [Finset.smul_sum]
      calc
        _ = ∑ j ∈ s, c j • points j := Finset.sum_congr rfl fun j hj => by
          rw [hd j hj, mul_smul]
        _ = 0 := rel
    have eq := hd i hi
    have dn : d i ≠ 0 := by
      intro z
      exact nz (by simp [eq, z])
    have pos : 0 < (d i).natAbs := Int.natAbs_pos.mpr dn
    have size : k = p * (d i).natAbs := by rw [← hk, eq, Int.natAbs_mul]; rfl
    have lt : (d i).natAbs < k := by nlinarith only [size, hp, pos]
    exact dn (ih _ lt d smallerRel rfl)

#print axioms independent_of_independent_images
end BSDReductionPoints