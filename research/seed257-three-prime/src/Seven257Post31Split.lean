import Seven257Force31
import Seven257Post31SupportFast
/-! Three residual intervals after the forced prime 31. The support removal
uses AlfredMelson's cancellation of odd demands and rational gains. -/
open Finset
namespace Seed257Post31Split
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

def oldBanned : Finset ℕ := {5,7,11,13,17,19,23,43,137,257,547}

def residual (D : ℕ) (T : ℚ) : Prop :=
  ∀ V : Finset ℕ, V ⊆ range (2^128+1) →
    (∀ q ∈ V, q.Prime ∧ 3 < q ∧ q ∉ insert 31 (insert 37 (insert 61 oldBanned))) →
    (∏q∈V,ordCompl[2](q+1)) ∣ D*∏q∈V,q →
    T*(1-1/2^90) ≤ ∏q∈V,(1+1/(q:ℚ)) →
    (∏q∈V,(1+1/(q:ℚ))) < T → False

theorem split {R : Finset ℕ}
    (bounded : R ⊆ range (2^128+1))
    (hp : ∀ q ∈ R, q.Prime ∧ 3 < q ∧ q ∉ oldBanned)
    (hc : (∏q∈R,ordCompl[2](q+1)) ∣ 2223*∏q∈R,q)
    (lo : (571311/524288:ℚ)*(1-1/2^90) ≤ ∏q∈R,(1+1/(q:ℚ)))
    (hi : (∏q∈R,(1+1/(q:ℚ))) < (571311/524288:ℚ))
    (only37 : residual 134199 (34489143/33554432:ℚ))
    (only61 : residual 135603 (34849971/33554432:ℚ))
    (both : residual 264069 (67865733/67108864:ℚ))
    : False := by
  have pr := fun q h => And.intro (hp q h).1 (hp q h).2.1
  have avoid := fun q h => (hp q h).2.2
  have has31 := Seed257No31.forced pr avoid hc lo hi
  let A : Finset ℕ := {31}
  have subset : A ⊆ R := by simpa [A] using has31
  obtain ⟨c,l,u⟩ := peel (S:=A) (U:=R) (D:=68913) (T:=(17710641/16777216:ℚ))
    subset (by decide +kernel) (by decide +kernel) hc lo hi
  have newAllowed : ∀ q ∈ R \ A, q ∉ ({5,7,11,13,17,19,23,31,43,137,257,547}:Finset ℕ) := by
    intro q h bad
    obtain ⟨inside,outside⟩ := mem_sdiff.mp h
    have inc : ({5,7,11,13,17,19,23,31,43,137,257,547}:Finset ℕ) ⊆ insert 31 oldBanned := by decide
    rcases mem_insert.mp (inc bad) with eq | old
    · exact outside (by simp [A,eq])
    · exact avoid q inside old
  have either := Seed257Post31.support (R:=R \ A)
    (fun q h => pr q (mem_sdiff.mp h).1) newAllowed c l u
  have needed : 37 ∈ R ∨ 61 ∈ R := either.imp (fun h => (mem_sdiff.mp h).1) (fun h => (mem_sdiff.mp h).1)
  have close (S : Finset ℕ) {D : ℕ} {T : ℚ} (take : S ⊆ R)
      (cover : ∀ q ∈ R, q=31 ∨ q=37 ∨ q=61 → q ∈ S)
      (capacity : (∏q∈S,ordCompl[2](q+1))*D = 2223*∏q∈S,q)
      (target : T*(∏q∈S,(1+1/(q:ℚ))) = 571311/524288)
      (doneCase : residual D T) : False := by
    obtain ⟨cc,ll,uu⟩ := peel take capacity target hc lo hi
    apply doneCase (R \ S) (fun q h => bounded (mem_sdiff.mp h).1) ?_ cc ll uu
    intro q h
    obtain ⟨inside,outside⟩ := mem_sdiff.mp h
    obtain ⟨prime,gt,old⟩ := hp q inside
    refine ⟨prime,gt,?_⟩
    simp only [mem_insert]
    rintro (e|e|e|b)
    · exact outside (cover q inside (.inl e))
    · exact outside (cover q inside (.inr (.inl e)))
    · exact outside (cover q inside (.inr (.inr e)))
    · exact old b
  by_cases h37 : 37∈R
  · by_cases h61 : 61∈R
    · apply close {31,37,61} ?_ ?_ (by decide +kernel) (by decide +kernel) both
      · simpa [insert_subset_iff] using And.intro has31 (And.intro h37 h61)
      · intro q _ hq
        simpa only [mem_insert,mem_singleton] using hq
    · apply close {31,37} ?_ ?_ (by decide +kernel) (by decide +kernel) only37
      · simpa [insert_subset_iff] using And.intro has31 h37
      · intro q hq hx
        rcases hx with e|e|e
        · simp [e]
        · simp [e]
        · exact (h61 (e ▸ hq)).elim
  · have h61 := needed.resolve_left h37
    apply close {31,61} ?_ ?_ (by decide +kernel) (by decide +kernel) only61
    · simpa [insert_subset_iff] using And.intro has31 h61
    · intro q hq hx
      rcases hx with e|e|e
      · simp [e]
      · exact (h37 (e ▸ hq)).elim
      · simp [e]

end Seed257Post31Split
#print axioms Seed257Post31Split.split
