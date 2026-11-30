import Seven257Restricted
import Seven257Post31BothG83
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s252 : S := (16382,[3,61,823,7103,16381],40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h252 : ¬Seed257Restricted.possible {37,61} s252 := by
  apply Seed257Restricted.cut {37,61} 13 0x2ea1220aa02832823a2320a6286883838c338c800e2923883888e33322888298ce08e2006a810 _ [] (by decide +kernel)
  simp

def s253 : S := (7104,[3,61,823,7103],26)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h253 : ¬Seed257Restricted.possible {37,61} s253 := by
  apply Seed257Restricted.cut {37,61} 18 0x3a883e0a080fb0ca6332038880a238ddce208a62083ca4ca33833608a220288888288288810a222884 _ [s251,s252] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h251,h252⟩

def s254 : S := (60902,[37,61,823,8191,36857],45)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h254 : ¬Seed257Restricted.possible {37,61} s254 := by
  apply Seed257Restricted.cut {37,61} 14 0x29f2898c38ce32862988280398ca0a02988a0e0cc84a2222320a2220 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
