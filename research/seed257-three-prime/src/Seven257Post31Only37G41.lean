import Seven257Restricted
import Seven257Post31Only37G39
import Seven257Post31Only37G40
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s123 : S := (242912,[127,191,6143,7933,8191,242911],67)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h123 : ¬Seed257Restricted.possible {37,61} s123 := by
  apply Seed257Restricted.cut {37,61} 12 0x3cb3c80ecca270ca2689c8388e0039e0a320b2883833880298ce30f0e0a220c0 _ [] (by decide +kernel)
  simp

def s124 : S := (131072,[127,191,6143,7591,7933,8191],62)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h124 : ¬Seed257Restricted.possible {37,61} s124 := by
  apply Seed257Restricted.cut {37,61} 12 0xa9e20a03a678882ca00a2280298a0e08a22038ca0a0e20e222880a0c0 _ [s123] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h123

def s125 : S := (7934,[127,191,3967,6143,7591],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h125 : ¬Seed257Restricted.possible {37,61} s125 := by
  apply Seed257Restricted.cut {37,61} 18 0x2a0ccf3c0e34ce228279e328228820e0283038cce1a2384a1e0a3224a2382260388a10a24e22208 _ [s119,s122] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h119,h122⟩

end Seven257Post31Only37
