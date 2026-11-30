import Seven257ThreeFlex
/-! In the residual interval obtained by removing 5, 7 and 13, exactly one of
17 and 19 must occur. The two finite checks use only divisibility by small primes. -/
open Finset
namespace Seed257Split
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem neither {R : Finset ℕ}
    (hp : ∀ q ∈ R, q.Prime ∧ 3 < q)
    (he : ∀ q ∈ R, q ∉ ({5,7,11,13,17,19,23,43,137,257,547} : Finset ℕ))
    (hc : (∏ q ∈ R, ordCompl[2](q+1)) ∣ 585 * ∏ q ∈ R,q)
    (lo : (150345/131072:ℚ)*(1-1/2^90) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
    (hi : (∏ q ∈ R,(1+1/(q:ℚ))) < (150345/131072:ℚ)) : False := by
  refine Seed257Flexible.sound [3,3,5,13] 5 ({5,7,11,13,17,19,23,43,137,257,547} : Finset ℕ) (by decide) (by decide)
    (fun _ => true) (fun _ _ => rfl) ⟨12,by decide +kernel⟩
    (fun q h => ⟨(hp q h).1,by have := (hp q h).2; omega⟩) ?_ hc ?_ ?_
  · intro q h hb
    rcases mem_insert.mp hb with e | hb
    · have := (hp q h).2
      omega
    · exact he q h hb
  · change ((257*(2^90-1)*585:ℕ):ℚ) ≤ ((2^(102+5):ℕ):ℚ)*(∏ q ∈ R,(1+1/(q:ℚ)))
    norm_num at lo ⊢
    linarith
  · change ((2^(102+5):ℕ):ℚ)*(∏ q ∈ R,(1+1/(q:ℚ))) < ((257*2^90*585:ℕ):ℚ)
    norm_num at hi ⊢
    linarith
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem both {R : Finset ℕ}
    (hp : ∀ q ∈ R, q.Prime ∧ 3 < q)
    (he : ∀ q ∈ R, q ∉ ({5,7,11,13,17,19,23,43,137,257,547} : Finset ℕ))
    (hc : (∏ q ∈ R, ordCompl[2](q+1)) ∣ 4199 * ∏ q ∈ R,q)
    (lo : (1079143/1048576:ℚ)*(1-1/2^90) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
    (hi : (∏ q ∈ R,(1+1/(q:ℚ))) < (1079143/1048576:ℚ)) : False := by
  refine Seed257Flexible.sound [13,17,19] 8 ({5,7,11,13,17,19,23,43,137,257,547} : Finset ℕ) (by decide) (by decide)
    (fun _ => true) (fun _ _ => rfl) ⟨12,by decide +kernel⟩
    (fun q h => ⟨(hp q h).1,by have := (hp q h).2; omega⟩) ?_ hc ?_ ?_
  · intro q h hb
    rcases mem_insert.mp hb with e | hb
    · have := (hp q h).2
      omega
    · exact he q h hb
  · change ((257*(2^90-1)*4199:ℕ):ℚ) ≤ ((2^(102+8):ℕ):ℚ)*(∏ q ∈ R,(1+1/(q:ℚ)))
    norm_num at lo ⊢
    linarith
  · change ((2^(102+8):ℕ):ℚ)*(∏ q ∈ R,(1+1/(q:ℚ))) < ((257*2^90*4199:ℕ):ℚ)
    norm_num at hi ⊢
    linarith
theorem peel {U S : Finset ℕ} {D origD : ℕ} {T origT : ℚ}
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



theorem exactly_one {V : Finset ℕ}
    (hp : ∀ q ∈ V, q.Prime ∧ 3 < q ∧ q ∉ ({5,7,11,13,23,43,137,257,547}:Finset ℕ))
    (hc : (∏q∈V,ordCompl[2](q+1)) ∣ 585*∏q∈V,q)
    (lo : (150345/131072:ℚ)*(1-1/2^90) ≤ ∏q∈V,(1+1/(q:ℚ)))
    (hi : (∏q∈V,(1+1/(q:ℚ))) < (150345/131072:ℚ)) :
    (17 ∈ V ∧ 19 ∉ V) ∨ (19 ∈ V ∧ 17 ∉ V) := by
  have atLeast : 17 ∈ V ∨ 19 ∈ V := by
    by_contra h
    push Not at h
    apply neither (R:=V) (fun q hq => ⟨(hp q hq).1,(hp q hq).2.1⟩) ?_ hc lo hi
    intro q hq hb
    have allowed := (hp q hq).2.2
    simp only [mem_insert,mem_singleton] at hb allowed
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> aesop
  have notBoth : ¬(17 ∈ V ∧ 19 ∈ V) := by
    rintro ⟨a,b⟩
    let S : Finset ℕ := {17,19}
    have sub : S ⊆ V := by simpa [S,insert_subset_iff] using And.intro a b
    obtain ⟨cap,lower,upper⟩ := peel (S:=S) (U:=V) (D:=4199)
      (T:=(1079143/1048576:ℚ)) sub (by decide +kernel) (by decide +kernel) hc lo hi
    apply both (R:=V \ S) (fun q h => ⟨(hp q (mem_sdiff.mp h).1).1,(hp q (mem_sdiff.mp h).1).2.1⟩) ?_ cap lower upper
    intro q h
    have f := (hp q (mem_sdiff.mp h).1).2.2
    have sep := (mem_sdiff.mp h).2
    simp only [S,mem_insert,mem_singleton] at sep f ⊢
    tauto
  rcases atLeast with a|b
  · exact Or.inl ⟨a,fun b => notBoth ⟨a,b⟩⟩
  · exact Or.inr ⟨b,fun a => notBoth ⟨a,b⟩⟩
#print axioms exactly_one
end Seed257Split
