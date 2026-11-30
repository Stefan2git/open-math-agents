import Cap17LocalModel
import Cap17LocalOracle
/-! Connection of the checked search root to the original seed-17 target. -/
open Finset
namespace Cap17Ratio
theorem interval {U : Finset ℕ} (hp : ∀q∈U,q.Prime)
    (hhi : 256*(∏q∈U,(q+1)) < 27*17*(∏q∈U,q))
    (hlo : 1-1/(2:ℚ)^90 ≤ ((256*(∏q∈U,(q+1)):ℕ):ℚ)/(27*17*(∏q∈U,q):ℕ)) :
    (27*17/256:ℚ)*(1-1/2^90) ≤ ∏q∈U,(1+1/(q:ℚ)) ∧
    (∏q∈U,(1+1/(q:ℚ))) < (27*17/256:ℚ) := by
  have denom : (0:ℚ) < ∏q∈U,(q:ℚ) := Finset.prod_pos fun q h => by exact_mod_cast (hp q h).pos
  have factor : (∏q∈U,(1+1/(q:ℚ)))*(∏q∈U,(q:ℚ)) = ∏q∈U,((q:ℚ)+1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q h
    have hq : (q:ℚ) ≠ 0 := by exact_mod_cast (hp q h).ne_zero
    field_simp
  push_cast at hlo
  have hz : (0:ℚ) < 459*∏q∈U,(q:ℚ) := by positivity
  have hl := (le_div_iff₀ hz).mp hlo
  have hu : (256:ℚ)*(∏q∈U,((q:ℚ)+1)) < 27*17*(∏q∈U,(q:ℚ)) := by
    simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using (Nat.cast_lt (α:=ℚ)).mpr hhi
  rw [← factor] at hl hu
  constructor
  · apply le_of_mul_le_mul_right _ denom
    linarith
  · apply lt_of_mul_lt_mul_right _ denom.le
    linarith

end Cap17Ratio

theorem Cap17Local.from_closed (h : CapacityFrontier.Closed Cap17Oracle.transition (3,[3,3,3],0)) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1.H1 := by
  intro U _ hp hcap hhi
  by_contra! hlo
  have prime := fun p hpU => (hp p hpU).1
  have fp : ∀q∈U,q.Prime ∧ q≠2 := fun q h => ⟨prime _ h, by have := (hp _ h).2.1; omega⟩
  have fe : ∀q∈U,q∉({3,17,23,137,547}:Finset ℕ) := by
    intro q h hb
    rcases mem_insert.mp hb with rfl | hx
    · have := (hp _ h).2.1; omega
    · exact (hp _ h).2.2 hx
  obtain ⟨lo,hi⟩ := Cap17Ratio.interval prime hhi hlo
  apply Cap17Local.Seed257Certificate.sound Cap17Filter.blocked17 Cap17Oracle.oracle Cap17Oracle.oracle_ok ?_ fp fe hcap lo hi
  exact h

#print axioms Cap17Local.from_closed
