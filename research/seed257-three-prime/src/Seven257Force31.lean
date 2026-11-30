import Seven257No31Closed
/-! A five-prime support obstruction for the seed-257 interval, using the
capacity argument of AlfredMelson and the dyadic enumeration of TLCSglobal and aroth01. -/
open Finset
namespace Seed257No31
private abbrev oddPart (q : ℕ) := ordCompl[2](q+1)
private abbrev gain (R : Finset ℕ) : ℚ := ∏ q ∈ R, (1+1/(q:ℚ))
private theorem unique_consumers {D : ℕ} {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ D)
    (capacity : (∏ q ∈ R, oddPart q) ∣ D * ∏ q ∈ R, q) : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
  intro r hR p hp q hq hd he
  by_contra hne
  have hprime := (hr r hR).1
  have h2 : ¬2 ∣ r := fun h =>
    (hr r hR).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm
  have hsub : ({p,q} : Finset ℕ) ⊆ R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rwa [Finset.mem_singleton.mp hx]
  have hpair : oddPart p*oddPart q ∣ ∏ v ∈ R,oddPart v := by
    have h := Finset.prod_dvd_prod_of_subset _ _ oddPart hsub
    simpa only [Finset.prod_pair hne] using h
  have rr : r*r ∣ D*∏ v ∈ R,v :=
    ((mul_dvd_mul (Nat.dvd_ordCompl_of_dvd_not_dvd hd h2)
      (Nat.dvd_ordCompl_of_dvd_not_dvd he h2)).trans hpair).trans capacity
  rw [← Finset.mul_prod_erase R (fun v : ℕ => v) hR,mul_left_comm] at rr
  have leftover := Nat.dvd_of_mul_dvd_mul_left hprime.pos rr
  rcases hprime.dvd_mul.mp leftover with h | h
  · exact (hr r hR).2.2 h
  · obtain ⟨v,hv,hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (fun v:ℕ=>v)).mp h
    exact (Finset.ne_of_mem_erase hv) ((Nat.prime_dvd_prime_iff_eq hprime (hr v (Finset.mem_of_mem_erase hv)).1).mp hdiv).symm

theorem forced {R : Finset ℕ}
    (hp : ∀ q ∈ R, q.Prime ∧ 3 < q)
    (he : ∀ q ∈ R, q ∉ ({5,7,11,13,17,19,23,43,137,257,547} : Finset ℕ))
    (hc : (∏ q ∈ R, ordCompl[2](q+1)) ∣ 2223 * ∏ q ∈ R, q)
    (lo : (571311/524288 : ℚ) * (1-1/2^90) ≤ ∏ q ∈ R, (1+1/(q:ℚ)))
    (hi : (∏ q ∈ R, (1+1/(q:ℚ))) < (571311/524288 : ℚ)) : 31 ∈ R := by
  by_contra no31
  apply closed
  refine ⟨R, ?_⟩
  have supply : ∀ q ∈ ([3,3,13,19] : List ℕ), q.Prime ∧ q ≠ 2 := by decide
  have external : ∀ q ∈ ([3,3,13,19] : List ℕ), q ∉ R := by
    intro q hq hr
    have z := hp q hr
    have avoid := he q hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,mem_insert,mem_singleton] at hq avoid
    rcases hq with rfl | rfl | rfl | rfl <;> aesop
  have noDiv : ∀ q ∈ R, q.Prime ∧ q≠2 ∧ ¬q ∣ 2223 := by
    intro q hq
    obtain ⟨prime,gt⟩ := hp q hq
    refine ⟨prime,by omega,?_⟩
    intro h
    change q ∣ 3*3*13*19 at h
    rcases prime.dvd_mul.mp h with x | z
    · rcases prime.dvd_mul.mp x with y | z
      · rcases prime.dvd_mul.mp y with z | z <;> have e := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_three).mp z <;> omega
      · have e := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 13)).mp z
        exact external q (by simp [e]) hq
    · have e := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 19)).mp z
      exact external q (by simp [e]) hq
  have small : ∀ q ∈ R, q ∉ (insert 3 CapacityFrontier.blocked : Finset ℕ) := by
    intro q hq hh
    rcases mem_insert.mp hh with e | hb
    · have := (hp q hq).2
      omega
    · have inc : CapacityFrontier.blocked ⊆ ({5,7,11,13,17,19,23,43,137,257,547}:Finset ℕ) := by decide
      exact he q hq (inc hb)
  have fiveprime : Nat.Prime 5 := by decide
  have no5 : 5 ∉ R := fun h => he 5 h (by decide)
  have no29 : 29 ∉ R := by
    intro member
    have unit : 5 ∣ ordCompl[2](29+1) := by decide +kernel
    have d := unit.trans ((Finset.dvd_prod_of_mem (fun q : ℕ => ordCompl[2](q+1)) member).trans hc)
    rcases fiveprime.dvd_mul.mp d with x | x
    · exact (by decide : ¬5 ∣ 2223) x
    · obtain ⟨q,hq,div⟩ := (fiveprime.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp x
      have eq := (Nat.prime_dvd_prime_iff_eq fiveprime (hp q hq).1).mp div
      exact no5 (eq.symm ▸ hq)
  have floor : ∀ q ∈ R, 32 ≤ q := by
    have certified : ∀ q ∈ range 32, q.Prime → 3 < q →
        q ∈ ({5,7,11,13,17,19,23,43,137,257,547}:Finset ℕ) ∨ q=29 ∨ q=31 := by decide
    intro q h
    by_contra! hlt
    rcases certified q (mem_range.mpr hlt) (hp q h).1 (hp q h).2 with excluded | eq | eq
    · exact he q h excluded
    · exact no29 (eq ▸ h)
    · exact no31 (eq ▸ h)
  have pos : (0:ℚ) < ∏ q ∈ R,(q:ℚ) := prod_pos fun q h => by exact_mod_cast (hp q h).1.pos
  have cross : gain R * (∏ q ∈ R,(q:ℚ)) = ∏ q ∈ R,((q:ℚ)+1) := by
    unfold gain
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro q h
    have nz : (q:ℚ) ≠ 0 := by exact_mod_cast (hp q h).1.ne_zero
    field_simp
  have a : (257*((2:ℚ)^90-1)*2223) ≤ (2^102*2^7:ℚ) * gain R := by
    change (571311/524288:ℚ)*(1-1/2^90) ≤ gain R at lo
    norm_num at lo ⊢
    linarith
  have b : (2^102*2^7:ℚ) * gain R < 257*2^90*2223 := by
    change gain R < (571311/524288:ℚ) at hi
    norm_num at hi ⊢
    linarith
  have a' := mul_le_mul_of_nonneg_right a pos.le
  have b' := mul_lt_mul_of_pos_right b pos
  rw [mul_assoc,cross] at b'
  rw [mul_assoc (2^102*2^7:ℚ),cross] at a'
  refine ⟨⟨?_,?_⟩,hc,fun q h => ⟨(hp q h).1,by have := (hp q h).2; omega⟩,
    supply,external,small,floor,by decide,unique_consumers noDiv hc⟩
  · change 257*(2^90-1)*2223*(∏ q ∈ R,q) ≤ 2^102*2^7*∏ q ∈ R,(q+1)
    apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    norm_num at a' ⊢
    exact a'
  · change 2^102*2^7*(∏ q ∈ R,(q+1)) < 257*2^90*2223*∏ q ∈ R,q
    apply (Nat.cast_lt (α := ℚ)).mp
    push_cast
    norm_num at b' ⊢
    exact b'

#print axioms forced
end Seed257No31
