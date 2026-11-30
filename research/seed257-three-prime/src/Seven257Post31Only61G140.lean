import Seven257Restricted
import Seven257Post31Only61G139
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s420 : S := (4832,[3,61,47,103,4831],28)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h420 : ¬Seed257Restricted.possible {37,61} s420 := by
  apply Seed257Restricted.cut {37,61} 16 0x3ba0a0384f89c838883838a080fc32888c838883838c828880a2233381398e60ca0a4e00 _ [s419,s418] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h419,h418⟩

def s421 : S := (3624,[3,61,47,103,151],23)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h421 : ¬Seed257Restricted.possible {37,61} s421 := by
  apply Seed257Restricted.cut {37,61} 14 0xa3882398ce0e79838c38288288883ca08a2200b0a238328a8c0800 _ [s420] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h420

def s422 : S := (2928,[47,103,151,2927],27)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h422 : ¬Seed257Restricted.possible {37,61} s422 := by
  apply Seed257Restricted.cut {37,61} 12 0x28c8e6ce4e082888c280e2680a26821e8289e0a0388a220a129288e68270e262820380 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
