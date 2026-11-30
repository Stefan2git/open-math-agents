import Seven257Restricted
/-! When 37 and 61 are both absent, the post-31 donor interval has an empty search tree after 24 levels. -/
namespace Seed257Post31
open CapacityFrontier
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem closed : ¬Seed257Restricted.possible {37,61} (32,[3,3,13,19,31],12) := by
  have h : Closed (Seed257Restricted.advance {37,61} 3) (32,[3,3,13,19,31],12) := by
    apply certify 26 _ [] (by decide +kernel)
    simp
  exact h _ (Seed257Restricted.laws {37,61} 3)
end Seed257Post31
#print axioms Seed257Post31.closed