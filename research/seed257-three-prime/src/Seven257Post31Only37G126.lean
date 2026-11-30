import Seven257Restricted
import Seven257Post31Only37G93
import Seven257Post31Only37G123
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s378 : S := (4944,[3,31,73,103,3061],27)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h378 : ¬Seed257Restricted.possible {37,61} s378 := by
  apply Seed257Restricted.cut {37,61} 18 0xa2269e292830e30a0a2183888e00a2220e263793823888282800e69282338288282e0ac0c0 _ [s371,s280,s370] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h371,h280,h370⟩

def s379 : S := (13184,[3,73,3061,7933,8191,13183],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h379 : ¬Seed257Restricted.possible {37,61} s379 := by
  apply Seed257Restricted.cut {37,61} 12 0x3e0e24fa4280b28c338c8390b8e288c0a802a82802a8280a8806ca0e14 _ [] (by decide +kernel)
  simp

def s380 : S := (210944,[3,3061,7933,8191,9343,210943],66)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h380 : ¬Seed257Restricted.possible {37,61} s380 := by
  apply Seed257Restricted.cut {37,61} 12 0x298cf3e8e42a0ec000e2e38a3000e828f3828ce0ec2a028a0002ab000e2a38a323002a804 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
