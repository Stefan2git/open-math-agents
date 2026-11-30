import Seven257Restricted
import Seven257Post31BothG32
import Seven257Post31BothG33
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s102 : S := (366522,[3,13,37,127,383,15607,16381],50)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h102 : ¬Seed257Restricted.possible {37,61} s102 := by
  apply Seed257Restricted.cut {37,61} 13 0xa698a0a03a0a0f21c3a881a988deb280c42a00a829e9a40f8828a381a8a000a236ea2000a38e8280000 _ [s101] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h101

def s103 : S := (15608,[3,13,37,127,383,8191,15607],49)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h103 : ¬Seed257Restricted.possible {37,61} s103 := by
  apply Seed257Restricted.cut {37,61} 15 0xab1e38a692800a6230b2a2e0a220c000e88e182820e9e0e3732832038c8288881a8a4e20a4e08e2202900 _ [s96,s98,s102] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h96,h98,h102⟩

def s104 : S := (246248,[3,127,1951,8191,98047,131071,246247],80)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h104 : ¬Seed257Restricted.possible {37,61} s104 := by
  apply Seed257Restricted.cut {37,61} 11 0x3a34a9338b2813f00e2238cca28302a04a638dce38729802a03f80a802a0a10 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
