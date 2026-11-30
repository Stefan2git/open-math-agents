import Seven257Restricted
import Seven257Post31BothG7
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s24 : S := (131072,[13,4603,8191,15583,75181],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h24 : ¬Seed257Restricted.possible {37,61} s24 := by
  apply Seed257Restricted.cut {37,61} 17 0x388f220a36a3380839a37288de0a830b0c8c08b2200a223888c0 _ [] (by decide +kernel)
  simp

def s25 : S := (15584,[13,37,127,4603,8191,15583],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h25 : ¬Seed257Restricted.possible {37,61} s25 := by
  apply Seed257Restricted.cut {37,61} 16 0xa28e9e902ca129e60e99a80b0388ce6c4a43828888000a829e0c288cc9328a30a0c0a84 _ [s24] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h24

def s26 : S := (8192,[13,37,127,487,4603,8191],46)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h26 : ¬Seed257Restricted.possible {37,61} s26 := by
  apply Seed257Restricted.cut {37,61} 14 0x2c8f9a378803cca0c8a232838282a20200a63382298e20c288872e678e0a1830e2802a23100 _ [s23,s25] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h23,h25⟩

end Seven257Post31Both
