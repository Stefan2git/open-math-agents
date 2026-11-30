import Seven257Restricted
import Seven257Post31BothG71
import Seven257Post31BothG73
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s222 : S := (15392,[3,61,127,1531,15391],35)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h222 : ¬Seed257Restricted.possible {37,61} s222 := by
  apply Seed257Restricted.cut {37,61} 13 0xa88298a21a43a48aa06a028e38e00a800aa80a0aa02800aa08a8202a23000a6b1a27228a28a00a80000 _ [s215,s214,s221] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h215,h214,h221⟩

def s223 : S := (31232,[13,127,1531,14207,31231],46)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h223 : ¬Seed257Restricted.possible {37,61} s223 := by
  apply Seed257Restricted.cut {37,61} 15 0x398e0a3728380a381b82838a9289c038e4e2388a2302a800a3e000a28a04b0a288a0a2804a73e609c0 _ [] (by decide +kernel)
  simp

def s224 : S := (9398,[3,13,37,61,127,1531],30)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h224 : ¬Seed257Restricted.possible {37,61} s224 := by
  apply Seed257Restricted.cut {37,61} 17 0xa2a81a2a0a800a260a0289ca0a2281e620b0a21f290c8a603ca0e982c0a2800a828229898ca8a030a2a0100 _ [s213,s222,s223] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h213,h222,h223⟩

end Seven257Post31Both
