import Seven257Post31Split
/-! A closed certified root with the indicated donor list proves the corresponding residual interval. -/
open Finset
namespace Seed257Post31Split

theorem residual_of_closed (L : List ℕ) (B D : ℕ) (T : ℚ)
    (primeDonors : ∀ p ∈ L,p.Prime ∧ p≠2)
    (unavailable : ∀ p ∈ L, p=3 ∨ p ∈ insert 31 (insert 37 (insert 61 oldBanned)))
    (eqD : L.prod=D) (no5D : ¬5 ∣ D)
    (lowerScale : (T*(1-1/(2:ℚ)^90))*((2^102*2^B:ℕ):ℚ) = ((257*(2^90-1)*D:ℕ):ℚ))
    (upperScale : T*((2^102*2^B:ℕ):ℚ) = ((257*2^90*D:ℕ):ℚ))
    (closed : ¬Seed257Restricted.possible {37,61} (32,L,B)) : residual D T := by
  intro R _ hp hc lo hi
  apply closed
  have hpos : (0:ℚ)<((2^102*2^B:ℕ):ℚ) := by positivity
  refine Seed257Restricted.realize (R:=R) (ban:={37,61}) (supply:=L) (floor:=32) (B:=B)
    (fun q h => ⟨(hp q h).1,(hp q h).2.1⟩) primeDonors ?_ ?_ ?_ (by decide) (eqD.symm ▸ hc) ?_ ?_
  · intro p mem present
    rcases unavailable p mem with eq|bad
    · have gt := (hp p present).2.1
      omega
    · exact (hp p present).2.2 bad
  · intro p present bad
    rcases mem_insert.mp bad with eq|disj
    · have gt := (hp p present).2.1
      omega
    · have incl : CapacityFrontier.blocked ∪ ({37,61}:Finset ℕ) ⊆ insert 31 (insert 37 (insert 61 oldBanned)) := by decide
      exact (hp p present).2.2 (incl disj)
  · have fivePrime : Nat.Prime 5 := by decide
    have no5 : 5∉R := fun h => (hp _ h).2.2 (by decide)
    have no29 : 29∉R := by
      intro member
      have unit : 5 ∣ ordCompl[2](29+1) := by decide +kernel
      have d := unit.trans ((Finset.dvd_prod_of_mem (fun q : ℕ => ordCompl[2](q+1)) member).trans hc)
      rcases fivePrime.dvd_mul.mp d with x|x
      · exact no5D x
      · obtain ⟨q,hq,div⟩ := (fivePrime.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp x
        have eq := (Nat.prime_dvd_prime_iff_eq fivePrime (hp q hq).1).mp div
        exact no5 (eq.symm ▸ hq)
    have small : ∀ q ∈ range 32, q.Prime → 3 < q →
        q ∈ insert 31 (insert 37 (insert 61 oldBanned)) ∨ q=29 := by decide
    intro q h
    by_contra! hlt
    rcases small q (mem_range.mpr hlt) (hp q h).1 (hp q h).2.1 with old | eq
    · exact (hp q h).2.2 old
    · exact no29 (eq ▸ h)
  · rw [eqD,← lowerScale]
    simpa only [mul_comm ((2^102*2^B:ℕ):ℚ) (∏ q ∈ R,(1+1/(q:ℚ)))] using mul_le_mul_of_nonneg_right lo hpos.le
  · rw [eqD,← upperScale]
    simpa only [mul_comm ((2^102*2^B:ℕ):ℚ) (∏ q ∈ R,(1+1/(q:ℚ)))] using mul_lt_mul_of_pos_right hi hpos
end Seed257Post31Split
#print axioms Seed257Post31Split.residual_of_closed