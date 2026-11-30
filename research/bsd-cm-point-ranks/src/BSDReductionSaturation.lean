import BSDReductionPoints

namespace BSDReductionPoints

theorem regular_of_coprime_torsion {A : Type*} [AddCommGroup A] {p : ℕ} (hp : p ≠ 0)
    (good : (Nat.card (Submodule.torsion ℤ A)).Coprime p) :
    ∀ x : A, (p : ℤ) • x = 0 → x = 0 := by
  intro x killed
  let T := Submodule.torsion ℤ A
  have ht : x ∈ T := (Submodule.mem_torsion_iff (R:=ℤ) x).mpr
    ⟨⟨(p : ℤ),mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast hp)⟩,killed⟩
  have eq : p • (⟨x,ht⟩ : T) = p • (0:T) := by
    apply Subtype.ext
    change p • x = p • (0:A)
    simpa using killed
  exact congrArg Subtype.val (good.nsmul_right_bijective.injective eq)

/-- A full-rank reduction also certifies that the subgroup spanned by the supplied
points is p-saturated. No finite generation of the ambient group is required. -/
theorem saturated_of_independent_images {ι A B : Type*} [Fintype ι]
    [AddCommGroup A] [AddCommGroup B] {p : ℕ} [Module (ZMod p) B]
    (regular : ∀ x : A, (p : ℤ) • x = 0 → x = 0)
    (f : A →+ B) (P : ι → A)
    (indep : LinearIndependent (ZMod p) (fun i => f (P i))) (x : A)
    (hx : (p:ℤ) • x ∈ Submodule.span ℤ (Set.range P)) :
    x ∈ Submodule.span ℤ (Set.range P) := by
  classical
  obtain ⟨c, rel⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  have eval : ∑ j, ((c j : ℤ) : ZMod p) • f (P j) = 0 := by
    calc
      _ = f (∑ j, c j • P j) := by simp [Int.cast_smul_eq_zsmul]
      _ = f ((p:ℤ) • x) := congrArg f rel
      _ = ((p:ZMod p) • f x) := by
        rw [map_zsmul]
        simpa only [Int.cast_natCast] using (Int.cast_smul_eq_zsmul (ZMod p) (p:ℤ) (f x)).symm
      _ = 0 := by simp
  have dvd (i : ι) : (p:ℤ) ∣ c i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (linearIndependent_iff'.mp indep Finset.univ (fun j => (c j : ZMod p)) eval i (Finset.mem_univ i))
  choose d hd using dvd
  apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
  refine ⟨d,sub_eq_zero.mp (regular _ ?_)⟩
  rw [smul_sub,Finset.smul_sum]
  apply sub_eq_zero.mpr
  exact (Finset.sum_congr rfl (fun i _ => by rw [hd i,mul_smul])).trans rel

#print axioms regular_of_coprime_torsion
#print axioms saturated_of_independent_images
end BSDReductionPoints