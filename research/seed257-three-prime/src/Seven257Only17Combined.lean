import Seven257Only17P37
import Seven257Only17Semantics
/-! The branch in which 17 is present and 19 is absent is impossible. -/
open Finset
namespace Seed257Only17
theorem impossible {V : Finset ℕ}
    (hp : ∀ q ∈ V, q.Prime ∧ 3 < q ∧ q ∉ ({5,7,11,13,23,43,137,257,547}:Finset ℕ))
    (hc : (∏q∈V,ordCompl[2](q+1)) ∣ 585*∏q∈V,q)
    (lo : (150345/131072:ℚ)*(1-1/2^90) ≤ ∏q∈V,(1+1/(q:ℚ)))
    (hi : (∏q∈V,(1+1/(q:ℚ))) < (150345/131072:ℚ)) :
    ¬(17 ∈ V ∧ 19 ∉ V) := by
  rintro ⟨has,absent⟩
  exact branch excluded hp hc lo hi has absent
#print axioms impossible
end Seed257Only17