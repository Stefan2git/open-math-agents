import Seven257Restricted
import Seven257Post31BothG19
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s60 : S := (2928,[3,61,127,443,1663],30)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h60 : ¬Seed257Restricted.possible {37,61} s60 := by
  apply Seed257Restricted.cut {37,61} 20 0xa69a60e230f83380f83833838029a60e0e30e30298630a0ce220a632828328880a0a2821 _ [s59] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h59

def s61 : S := (262112,[61,127,1663,8191,131071,170047],67)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h61 : ¬Seed257Restricted.possible {37,61} s61 := by
  apply Seed257Restricted.cut {37,61} 13 0x2889a24e938e0a030f88a38138a7982880e6933298a003e4a224e38c3938388e0a03c039e4c30 _ [] (by decide +kernel)
  simp

def s62 : S := (2658,[61,127,1663,2657],31)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h62 : ¬Seed257Restricted.possible {37,61} s62 := by
  apply Seed257Restricted.cut {37,61} 15 0xe3e60a203c8ca62800e88a203e20e0e1e033cc829a4c8c380a22338331f29e0a62882803372280 _ [s61] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h61

end Seven257Post31Both
