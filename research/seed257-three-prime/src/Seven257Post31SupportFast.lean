import Seven257Post31Closed
import Seven257RestrictedInit
/-! In the residual interval obtained after removing 5, 7, 13, 19 and 31,
at least one of 37 and 61 occurs. -/
open Finset
namespace Seed257Post31
set_option maxHeartbeats 1600000 in
theorem support {R : Finset ℕ}
    (hp : ∀ q ∈ R, q.Prime ∧ 3 < q)
    (he : ∀ q ∈ R, q ∉ ({5,7,11,13,17,19,23,31,43,137,257,547} : Finset ℕ))
    (hc : (∏ q ∈ R, ordCompl[2](q+1)) ∣ 68913 * ∏ q ∈ R, q)
    (lo : (17710641/16777216 : ℚ) * (1-1/2^90) ≤ ∏ q ∈ R, (1+1/(q:ℚ)))
    (hi : (∏ q ∈ R, (1+1/(q:ℚ))) < (17710641/16777216 : ℚ)) :
    37 ∈ R ∨ 61 ∈ R := by
  by_contra neither
  have no37 : 37 ∉ R := fun h => neither (.inl h)
  have no61 : 61 ∉ R := fun h => neither (.inr h)
  apply closed
  refine Seed257Restricted.realize (R:=R) (ban:={37,61}) (supply:=[3,3,13,19,31]) (floor:=32) (B:=12) hp (by decide) ?_ ?_ ?_ (by decide) hc ?_ ?_
  · intro q member h
    have gt := (hp q h).2
    have avoid := he q h
    simp only [List.mem_cons,List.not_mem_nil,or_false,mem_insert,mem_singleton] at member avoid
    rcases member with rfl | rfl | rfl | rfl | rfl <;> aesop
  · intro q h forbidden
    rcases mem_insert.mp forbidden with eq | disj
    · have gt := (hp q h).2
      omega
    · rcases mem_union.mp disj with old | ban
      · have incl : CapacityFrontier.blocked ⊆ ({5,7,11,13,17,19,23,31,43,137,257,547}:Finset ℕ) := by decide
        exact he q h (incl old)
      · simp only [mem_insert,mem_singleton] at ban
        rcases ban with rfl | rfl
        · exact no37 h
        · exact no61 h
  · have fiveprime : Nat.Prime 5 := by decide
    have no5 : 5 ∉ R := fun h => he 5 h (by decide)
    have no29 : 29 ∉ R := by
      intro member
      have unit : 5 ∣ ordCompl[2](29+1) := by decide +kernel
      have d := unit.trans ((Finset.dvd_prod_of_mem (fun q : ℕ => ordCompl[2](q+1)) member).trans hc)
      rcases fiveprime.dvd_mul.mp d with x | x
      · exact (by decide : ¬5 ∣ 68913) x
      · obtain ⟨q,hq,div⟩ := (fiveprime.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp x
        have eq := (Nat.prime_dvd_prime_iff_eq fiveprime (hp q hq).1).mp div
        exact no5 (eq.symm ▸ hq)
    intro q h
    by_contra! hlt
    have check : ∀ q ∈ range 32, q.Prime → 3 < q →
        q ∈ ({5,7,11,13,17,19,23,31,43,137,257,547}:Finset ℕ) ∨ q=29 := by decide
    rcases check q (mem_range.mpr hlt) (hp q h).1 (hp q h).2 with ban | eq
    · exact he q h ban
    · exact no29 (eq ▸ h)
  · change ((257*(2^90-1)*68913:ℕ):ℚ) ≤ ((2^102*2^12:ℕ):ℚ)*(∏ q ∈ R,(1+1/(q:ℚ)))
    norm_num at lo ⊢
    linarith
  · change ((2^102*2^12:ℕ):ℚ)*(∏ q ∈ R,(1+1/(q:ℚ))) < ((257*2^90*68913:ℕ):ℚ)
    norm_num at hi ⊢
    linarith
end Seed257Post31
#print axioms Seed257Post31.support