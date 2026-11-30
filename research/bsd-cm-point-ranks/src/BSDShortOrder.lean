import BSDShortDyadic

namespace ShortDyadic
open WeierstrassCurve WeierstrassCurve.Affine

private def xVal {W : WeierstrassCurve.Affine ℚ} : W.Point → ℤ
  | .zero => 0
  | .some x _ _ => padicValRat 2 x

theorem valuation_after_doublings {a b : ℤ} {x y : ℚ} (h : (curve a b).Nonsingular x y)
    (hx : padicValRat 2 x < 0) (k : ℕ) :
    ∃ u v : ℚ, ∃ h' : (curve a b).Nonsingular u v,
      (2^k : ℕ) • (Point.some x y h) = Point.some u v h' ∧
      padicValRat 2 u = padicValRat 2 x - 2*(k:ℤ) := by
  induction k with
  | zero => exact ⟨x,y,h,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨u,v,hu,pt,val⟩ := ih
    obtain ⟨w,z,hw,dbl,step⟩ := double_x hu (by rw [val]; omega)
    refine ⟨w,z,hw,?_,?_⟩
    · rw [pow_succ',mul_smul,pt,dbl]
    · rw [step,val]; push_cast; ring

theorem infinite_order {a b : ℤ} {x y : ℚ} (h : (curve a b).Nonsingular x y)
    (hx : padicValRat 2 x < 0) : ¬ IsOfFinAddOrder (Point.some x y h) := by
  let P := Point.some x y h
  have value (k : ℕ) : xVal ((2^k : ℕ) • P) = padicValRat 2 x - 2*(k:ℤ) := by
    obtain ⟨u,v,h',eq,val⟩ := valuation_after_doublings h hx k
    rw [show P = Point.some x y h from rfl,eq]
    exact val
  intro torsion
  have pos : 0 < addOrderOf P := addOrderOf_pos_iff.mpr torsion
  let rem (k : ℕ) : Fin (addOrderOf P) := ⟨2^k % addOrderOf P,Nat.mod_lt _ pos⟩
  apply not_injective_infinite_finite rem
  intro i j same
  have eq : (2^i : ℕ) • P = (2^j : ℕ) • P := by
    rw [←mod_addOrderOf_nsmul P (2^i),←mod_addOrderOf_nsmul P (2^j)]
    exact congrArg (fun t : ℕ => t • P) (congrArg Fin.val same)
  have v := congrArg xVal eq
  rw [value,value] at v
  omega

theorem one_le_rank_of_infinite_order {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (P : A) (no : ¬ IsOfFinAddOrder P) : 1 ≤ Module.finrank ℤ A := by
  have nz : ∀ c : ℤ, c • P = 0 → c = 0 := by
    intro c killed
    by_contra hcn
    have hc : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hcn
    have kills : c.natAbs • P = 0 := by
      cases c with
      | ofNat k => simpa using killed
      | negSucc k => simpa using killed
    exact no (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_,Nat.pos_of_ne_zero hc,kills⟩)
  have li : LinearIndependent ℤ (fun _ : Fin 1 => P) := by
    apply linearIndependent_iff'.mpr
    intro s c rel i hi
    have S : s = {i} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hi,fun j _ => Subsingleton.elim j i⟩
    apply nz
    simpa [S] using rel
  simpa using li.fintype_card_le_finrank

theorem positive_rank {a b : ℤ} [Module.Finite ℤ (curve a b).Point]
    {x y : ℚ} (h : (curve a b).Nonsingular x y) (hx : padicValRat 2 x < 0) :
    1 ≤ Module.finrank ℤ (curve a b).Point := by
  let P := Point.some x y h
  have no := infinite_order h hx
  exact one_le_rank_of_infinite_order P no

#print axioms infinite_order
#print axioms positive_rank
end ShortDyadic