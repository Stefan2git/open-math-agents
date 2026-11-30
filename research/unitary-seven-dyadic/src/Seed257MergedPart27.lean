import Seed257MergedPart26
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenComponents
open Finset

theorem component_input : ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False := by
  intro h m F P choice pos lo hi pr eq
  have real : Realizes ⟨3,h,2^((3^h).log2),∅⟩ :=
    ⟨F,m,P,pos,lo,hi,fun p hp=>⟨(pr p hp).1,(pr p hp).2.1,(pr p hp).2⟩,by simp,by simpa using eq⟩
  rcases choice with rfl|rfl
  · exact charge1_impossible real
  · exact charge2_impossible real

end SevenComponents


