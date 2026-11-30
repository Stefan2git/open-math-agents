import Seven257Restricted
import Seven257Post31Only61G18
import Seven257Post31Only61G20
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s63 : S := (262112,[61,127,191,751,1663,8191,155383],67)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h63 : ¬Seed257Restricted.possible {37,61} s63 := by
  apply Seed257Restricted.cut {37,61} 13 0x2e20e22c81a4a66980a693e0a20a0e208038f83338e0c0e62828a00a320288c2898a20a0a0a3220a00 _ [s56,s60] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h56,h60⟩

def s64 : S := (155384,[61,127,191,751,1663,8191,19423],64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h64 : ¬Seed257Restricted.possible {37,61} s64 := by
  apply Seed257Restricted.cut {37,61} 12 0xe3898cc29ce0ca4e4ca263320388cc8c2cce0ce20e2302888e00 _ [s55] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h55

def s65 : S := (532610822,[127,19423,1048573,1270531,2096893,15990781,33554167,49217527],153)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h65 : ¬Seed257Restricted.possible {37,61} s65 := by
  apply Seed257Restricted.cut {37,61} 12 0x3e980ffa003fa0a00fc0fc2c00b3386890a27e0ce03f8d0a80b8280a82828803898a0e0b33838c03ca00 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
