import Seven257Restricted
import Seven257Post31Only61G21
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s66 : S := (2096894,[61,127,751,19423,131071,1048573,1270531,2096893],111)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h66 : ¬Seed257Restricted.possible {37,61} s66 := by
  apply Seed257Restricted.cut {37,61} 19 0xe9e03a28129a73a31ccc3e282807dca003e783e34fce138f78a4a600e3700390a872880a2234a4f02f00 _ [s65] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h65

def s67 : S := (73441664,[127,1663,19423,1048447,1048573,7995391,67108351,73441663],143)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h67 : ¬Seed257Restricted.possible {37,61} s67 := by
  apply Seed257Restricted.cut {37,61} 20 0x3ca72930e34a270a68da62803f38c0a80a828129f829ce06933c3820ce0a83380e380288a1a4a28029a0c0f1 _ [] (by decide +kernel)
  simp

def s68 : S := (64600898,[127,131071,573763,1048447,1048573,7995391,64600897],128)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h68 : ¬Seed257Restricted.possible {37,61} s68 := by
  apply Seed257Restricted.cut {37,61} 14 0x28dcfae003e2e00f2e0388c04e7e70298c8a0298c8b0a038c8a0a0a28068ce0e310a33838c690de372260 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
