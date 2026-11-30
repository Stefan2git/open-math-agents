import Seven257Restricted
import Seven257Post31Only61G93
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s282 : S := (524288,[3,13,47,127,487,4831,8191,524287],67)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h282 : ¬Seed257Restricted.possible {37,61} s282 := by
  apply Seed257Restricted.cut {37,61} 13 0x3a18a1f29828860e22988c3e1a30e00f8e69c03e829df4e3696d30000 _ [s281,s280] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h281,h280⟩

def s283 : S := (274668,[3,13,47,127,487,4831,8191],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h283 : ¬Seed257Restricted.possible {37,61} s283 := by
  apply Seed257Restricted.cut {37,61} 15 0xa22682b13898ce0a88802a30e2822e0e832c3e0cb0a22202888a22a2028a0a0aa828000000 _ [s282] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h282

def s284 : S := (49938432,[3,13,47,127,487,4831,262111,524287],72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h284 : ¬Seed257Restricted.possible {37,61} s284 := by
  apply Seed257Restricted.cut {37,61} 16 0x3e68a328390e33e338a4f29a800002a8e383a00e28288ce0a302ca0b280380a27b00eaa102ad3eaa0000000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
