import Seven257Restricted
/-! Realization of a rational residual interval in the dyadic search model
for any prime donor list, lower bound and finite exclusion set. -/
open Finset
namespace Seed257Restricted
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

private theorem prime_mem_of_dvd_list {p : ℕ} (hp : p.Prime) {L : List ℕ}
    (hL : ∀ d ∈ L, d.Prime) (hd : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil => exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
  | cons d ds ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp
        (hL d List.mem_cons_self)).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun e he => hL e (List.mem_cons_of_mem _ he)) h)

theorem realize {ban : Finset ℕ} {supply : List ℕ} {R : Finset ℕ} {floor B : ℕ}
    (hp : ∀ p ∈ R, p.Prime ∧ 3 < p)
    (donors : ∀ p ∈ supply, p.Prime ∧ p≠2)
    (external : ∀ p ∈ supply, p ∉ R)
    (eligible : ∀ p ∈ R, p ∉ insert 3 (CapacityFrontier.blocked ∪ ban))
    (least : ∀ p ∈ R, floor ≤ p) (floor3 : 3 ≤ floor)
    (cap : (∏ q ∈ R,ordCompl[2](q+1)) ∣ supply.prod * ∏ q ∈ R,q)
    (lo : ((257*(2^90-1)*supply.prod:ℕ):ℚ) ≤ ((2^102*2^B:ℕ):ℚ)*(∏ q ∈ R,(1+1/(q:ℚ))))
    (hi : ((2^102*2^B:ℕ):ℚ)*(∏ q ∈ R,(1+1/(q:ℚ))) < ((257*2^90*supply.prod:ℕ):ℚ)) :
    possible ban (floor,supply,B) := by
  refine ⟨R,?_⟩
  have prime : ∀ q ∈ R, q.Prime ∧ q ≠ 2 := fun q h => ⟨(hp q h).1,by have := (hp q h).2; omega⟩
  have noDiv : ∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ ¬q ∣ supply.prod := by
    intro q h
    obtain ⟨pr,neq⟩ := prime q h
    exact ⟨pr,neq,fun d => external q (prime_mem_of_dvd_list pr (fun p h => (donors p h).1) d) h⟩
  have pos : (0:ℚ) < ∏ q ∈ R,(q:ℚ) := prod_pos fun q h => by exact_mod_cast (hp q h).1.pos
  have cross : (∏ q ∈ R,(1+1/(q:ℚ))) * (∏ q ∈ R,(q:ℚ)) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro q h
    have nz : (q:ℚ) ≠ 0 := by exact_mod_cast (hp q h).1.ne_zero
    field_simp
  have l := mul_le_mul_of_nonneg_right lo pos.le
  have u := mul_lt_mul_of_pos_right hi pos
  rw [mul_assoc ((2^102*2^B:ℕ):ℚ),cross] at l u
  refine ⟨⟨?_,?_⟩,cap,prime,donors,external,eligible,least,floor3,unique_consumers noDiv cap⟩
  · apply (Nat.cast_le (α:=ℚ)).mp
    simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using l
  · apply (Nat.cast_lt (α:=ℚ)).mp
    simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using u

end Seed257Restricted
#print axioms Seed257Restricted.realize
