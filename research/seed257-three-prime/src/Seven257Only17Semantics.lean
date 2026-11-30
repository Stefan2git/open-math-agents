import Seven257StopQuad
/-! A five-prime support obstruction for the seed-257 interval, using the
capacity argument of AlfredMelson and the dyadic enumeration of TLCSglobal and aroth01. -/
open Finset
namespace Seed257Only17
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

theorem residual (closed : ¬CapacityStopQuad.possible (20,[5,13,17],6)) {R : Finset ℕ}
    (hp : ∀ q ∈ R, q.Prime ∧ 3 < q)
    (he : ∀ q ∈ R, q ∉ ({5,7,11,13,17,19,23,43,137,257,547} : Finset ℕ))
    (hc : (∏ q ∈ R, ordCompl[2](q+1)) ∣ 1105 * ∏ q ∈ R, q)
    (lo : (283985/262144 : ℚ) * (1-1/2^90) ≤ ∏ q ∈ R, (1+1/(q:ℚ)))
    (hi : (∏ q ∈ R, (1+1/(q:ℚ))) < (283985/262144 : ℚ)) : False := by
  apply closed
  refine ⟨R, ?_⟩
  have supply : ∀ q ∈ ([5,13,17] : List ℕ), q.Prime ∧ q ≠ 2 := by decide
  have external : ∀ q ∈ ([5,13,17] : List ℕ), q ∉ R := by
    intro q hq hr
    have incl : ∀ z ∈ ([5,13,17] : List ℕ), z ∈ ({5,7,11,13,17,19,23,43,137,257,547}:Finset ℕ) := by decide
    exact he q hr (incl q hq)
  have noDiv : ∀ q ∈ R, q.Prime ∧ q≠2 ∧ ¬q ∣ 1105 := by
    intro q hq
    obtain ⟨prime,gt⟩ := hp q hq
    refine ⟨prime,by omega,?_⟩
    intro h
    change q ∣ 5*13*17 at h
    rcases prime.dvd_mul.mp h with two | last
    · rcases prime.dvd_mul.mp two with a | b
      · have e := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 5)).mp a
        exact external q (by simp [e]) hq
      · have e := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 13)).mp b
        exact external q (by simp [e]) hq
    · have e := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 17)).mp last
      exact external q (by simp [e]) hq
  have small : ∀ q ∈ R, q ∉ (insert 3 CapacityFrontier.blocked : Finset ℕ) := by
    intro q hq hh
    rcases mem_insert.mp hh with e | hb
    · have := (hp q hq).2
      omega
    · have inc : CapacityFrontier.blocked ⊆ ({5,7,11,13,17,19,23,43,137,257,547}:Finset ℕ) := by decide
      exact he q hq (inc hb)
  have floor : ∀ q ∈ R, 20 ≤ q := by
    have certified : ∀ q ∈ range 20, q.Prime → 3 < q → q ∈ ({5,7,11,13,17,19,23,43,137,257,547}:Finset ℕ) := by decide
    intro q h
    by_contra! hlt
    exact he q h (certified q (mem_range.mpr hlt) (hp q h).1 (hp q h).2)
  have pos : (0:ℚ) < ∏ q ∈ R,(q:ℚ) := prod_pos fun q h => by exact_mod_cast (hp q h).1.pos
  have cross : gain R * (∏ q ∈ R,(q:ℚ)) = ∏ q ∈ R,((q:ℚ)+1) := by
    unfold gain
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro q h
    have nz : (q:ℚ) ≠ 0 := by exact_mod_cast (hp q h).1.ne_zero
    field_simp
  have a : (257*((2:ℚ)^90-1)*1105) ≤ (2^102*2^6:ℚ) * gain R := by
    change (283985/262144:ℚ)*(1-1/2^90) ≤ gain R at lo
    norm_num at lo ⊢
    linarith
  have b : (2^102*2^6:ℚ) * gain R < 257*2^90*1105 := by
    change gain R < (283985/262144:ℚ) at hi
    norm_num at hi ⊢
    linarith
  have a' := mul_le_mul_of_nonneg_right a pos.le
  have b' := mul_lt_mul_of_pos_right b pos
  rw [mul_assoc,cross] at b'
  rw [mul_assoc (2^102*2^6:ℚ),cross] at a'
  refine ⟨⟨?_,?_⟩,hc,fun q h => ⟨(hp q h).1,by have := (hp q h).2; omega⟩,
    supply,external,small,floor,by decide,unique_consumers noDiv hc⟩
  · change 257*(2^90-1)*1105*(∏ q ∈ R,q) ≤ 2^102*2^6*∏ q ∈ R,(q+1)
    apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    norm_num at a' ⊢
    exact a'
  · change 2^102*2^6*(∏ q ∈ R,(q+1)) < 257*2^90*1105*∏ q ∈ R,q
    apply (Nat.cast_lt (α := ℚ)).mp
    push_cast
    norm_num at b' ⊢
    exact b'
private theorem peel {U S : Finset ℕ} {D origD : ℕ} {T origT : ℚ}
    (hs : S ⊆ U)
    (hd : (∏q∈S,ordCompl[2](q+1))*D = origD*∏q∈S,q)
    (ht : T*(∏q∈S,(1+1/(q:ℚ))) = origT)
    (hc : (∏q∈U,ordCompl[2](q+1)) ∣ origD*∏q∈U,q)
    (lo : origT*(1-1/2^90) ≤ ∏q∈U,(1+1/(q:ℚ)))
    (hi : (∏q∈U,(1+1/(q:ℚ))) < origT) :
    (∏q∈U \ S,ordCompl[2](q+1)) ∣ D*∏q∈U \ S,q ∧
    T*(1-1/2^90) ≤ ∏q∈U \ S,(1+1/(q:ℚ)) ∧
    (∏q∈U \ S,(1+1/(q:ℚ))) < T := by
  have dem := Finset.prod_sdiff hs (f:=fun q => ordCompl[2](q+1))
  have sup := Finset.prod_sdiff hs (f:=fun q : ℕ => q)
  have mass := Finset.prod_sdiff hs (f:=fun q : ℕ => 1+1/(q:ℚ))
  have spos : 0 < ∏q∈S,ordCompl[2](q+1) :=
    Finset.prod_pos fun q _ => Nat.ordCompl_pos 2 (by omega)
  have mpos : (0:ℚ) < ∏q∈S,(1+1/(q:ℚ)) :=
    Finset.prod_pos fun q h => by positivity
  constructor
  · rw [← dem, ← sup] at hc
    apply Nat.dvd_of_mul_dvd_mul_left spos
    convert hc using 1
    · exact Nat.mul_comm _ _
    · calc
        _ = ((∏q∈S,ordCompl[2](q+1))*D)*(∏q∈U \ S,q) := by ring
        _ = _ := by rw [hd]; ring
  · rw [← mass, ← ht] at lo hi
    constructor
    · apply le_of_mul_le_mul_right _ mpos
      rw [mul_right_comm T _ _] at lo
      exact lo
    · exact (mul_lt_mul_iff_left₀ mpos).mp hi



theorem branch (closed : ¬CapacityStopQuad.possible (20,[5,13,17],6)) {V : Finset ℕ}
    (hp : ∀ q ∈ V, q.Prime ∧ 3 < q ∧ q ∉ ({5,7,11,13,23,43,137,257,547}:Finset ℕ))
    (hc : (∏q∈V,ordCompl[2](q+1)) ∣ 585*∏q∈V,q)
    (lo : (150345/131072:ℚ)*(1-1/2^90) ≤ ∏q∈V,(1+1/(q:ℚ)))
    (hi : (∏q∈V,(1+1/(q:ℚ))) < (150345/131072:ℚ))
    (has17 : 17 ∈ V) (no19 : 19 ∉ V) : False := by
  let S : Finset ℕ := {17}
  have sub : S ⊆ V := by simpa [S] using has17
  obtain ⟨cap,lower,upper⟩ := peel (S:=S) (U:=V) (D:=1105)
    (T:=(283985/262144:ℚ)) sub (by decide +kernel) (by decide +kernel) hc lo hi
  apply residual closed (R:=V \ S) (fun q h => ⟨(hp q (mem_sdiff.mp h).1).1,(hp q (mem_sdiff.mp h).1).2.1⟩) ?_ cap lower upper
  intro q h bad
  obtain ⟨inside,outside⟩ := mem_sdiff.mp h
  have forbid := (hp q inside).2.2
  have nineteen : q ≠ 19 := fun e => no19 (e ▸ inside)
  simp only [S,mem_insert,mem_singleton] at bad outside forbid
  tauto
#print axioms branch
end Seed257Only17
