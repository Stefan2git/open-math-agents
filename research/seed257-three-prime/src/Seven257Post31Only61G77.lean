import Seven257Restricted
import Seven257Post31Only61G72
import Seven257Post31Only61G73
import Seven257Post31Only61G75
import Seven257Post31Only61G76
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s231 : S := (6144,[61,127,751,1663,4831,6143],54)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h231 : ¬Seed257Restricted.possible {37,61} s231 := by
  apply Seed257Restricted.cut {37,61} 15 0x3a0a20e20e30e2280a20e3283098a1e78398ca2310e788e21280a1fe30f0a663c830a28822880a128980380 _ [s230,s229] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h230,h229⟩

def s232 : S := (144168,[3,1663,4831,6007,15493,131071],64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h232 : ¬Seed257Restricted.possible {37,61} s232 := by
  apply Seed257Restricted.cut {37,61} 13 0x3f88aa0aa0001a6c69ed0a842f00a283869290b828a1f8380a9a80288c299a660e0a228280a000ea084 _ [] (by decide +kernel)
  simp

def s233 : S := (6008,[3,61,127,751,1663,4831],43)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h233 : ¬Seed257Restricted.possible {37,61} s233 := by
  apply Seed257Restricted.cut {37,61} 14 0xe22288388c2803e38ca0e2138a00a29a029a26302a0ca1002cca0a6892800 _ [s217,s216,s219,s225,s231] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h217,h216,h219,h225,h231⟩

end Seven257Post31Only61
