import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s219 : S := (81314048,[3,127,149503,524287,4194271,33548287,65011447,81314047],140)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h219 : ¬Seed257Restricted.possible {37,61} s219 := by
  apply Seed257Restricted.cut {37,61} 11 0x39cce1a26328878dca0e21e2938388388a0688ce0bc2a02ca02a0a0a20001 _ [] (by decide +kernel)
  simp

def s220 : S := (54493184,[3,127,191,1663,149503,524287,4194271,8126431,33548287],129)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h220 : ¬Seed257Restricted.possible {37,61} s220 := by
  apply Seed257Restricted.cut {37,61} 13 0xe388939eea0003a69aa8003a4aaa800000e782ce18a738b82800a84a60e2d82c029ea00a2cea80000 _ [s219] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h219

def s221 : S := (204546202032,[3,127,191,1663,149503,524287,8126431,33548287,33554167,2147483647],163)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h221 : ¬Seed257Restricted.possible {37,61} s221 := by
  apply Seed257Restricted.cut {37,61} 16 0x2ca1e7ca3128de7c00e7c68a2aa00129ae043e8c1aa02a80aaabb000000aa128a82a0aab000000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
