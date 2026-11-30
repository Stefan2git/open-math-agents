import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s183 : S := (1572608,[61,127,151,1663,6007,8191,524287,1572607],92)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h183 : ¬Seed257Restricted.possible {37,61} s183 := by
  apply Seed257Restricted.cut {37,61} 13 0x3fce828a0028a2800a78e8282887838a0e00f378c38ca2803da2840a203a0a20e80b2282b000 _ [] (by decide +kernel)
  simp

def s184 : S := (25161728,[61,127,151,1663,6007,6143,8191,1048573],85)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h184 : ¬Seed257Restricted.possible {37,61} s184 := by
  apply Seed257Restricted.cut {37,61} 10 0x3e8c0a288a200f2929a62803a0e83f800a3a0ea0003e30a80a28a0a2a003a2828a80000 _ [] (by decide +kernel)
  simp

def s185 : S := (23982272,[61,127,151,1663,6007,6143,8191,1048573],85)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h185 : ¬Seed257Restricted.possible {37,61} s185 := by
  apply Seed257Restricted.cut {37,61} 11 0xa693289e98a18a00e67cb002e0e287380f3387e98b0038ce0e3381b2839c0f8e803cea00000 _ [s184] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h184

end Seven257Post31Only61
