import Seven257Restricted
import Seven257Post31Only61G119
import Seven257Post31Only61G120
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s363 : S := (770048,[47,487,607,1531,8191,13183,131071,524287],93)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h363 : ¬Seed257Restricted.possible {37,61} s363 := by
  apply Seed257Restricted.cut {37,61} 14 0x38cf82e0e039282870e98ca328800a22236e4a439e333880b0e7a02800e228273838a2038c0e2c70 _ [] (by decide +kernel)
  simp

def s364 : S := (131072,[47,487,607,1531,8191,13183,131071],74)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h364 : ¬Seed257Restricted.possible {37,61} s364 := by
  apply Seed257Restricted.cut {37,61} 13 0x3888db9290e788ce202c39a80a00e928783888cdc29e80e2878388288a00f40288c4 _ [s363,s362] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h363,h362⟩

def s365 : S := (8192,[47,103,487,607,1531,8191],50)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h365 : ¬Seed257Restricted.possible {37,61} s365 := by
  apply Seed257Restricted.cut {37,61} 12 0x2a0c8ca82a529829b4c280e2324e232029eccf8a0303e0e280e0a2820000 _ [s361,s360,s359,s364] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h361,h360,h359,h364⟩

end Seven257Post31Only61
