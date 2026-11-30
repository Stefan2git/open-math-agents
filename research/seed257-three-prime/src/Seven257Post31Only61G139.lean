import Seven257Restricted
import Seven257Post31Only61G125
import Seven257Post31Only61G126
import Seven257Post31Only61G138
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s417 : S := (262112,[61,47,79087,131071,154591,262111],76)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h417 : ¬Seed257Restricted.possible {37,61} s417 := by
  apply Seed257Restricted.cut {37,61} 14 0xe298a630c3ce838ce0cf68c28330a40a22823039e78c8c0e4e2233820e2230a00 _ [s416] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h416

def s418 : S := (154592,[61,47,8191,79087,131071,154591],71)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h418 : ¬Seed257Restricted.possible {37,61} s418 := by
  apply Seed257Restricted.cut {37,61} 14 0xea08e439e3783383880e89298a60cce080a228220389e0e20a2280e0a2320e0a22330a0a2222200 _ [s417] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h417

def s419 : S := (4944,[3,61,47,103,4831],28)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h419 : ¬Seed257Restricted.possible {37,61} s419 := by
  apply Seed257Restricted.cut {37,61} 19 0xe98828939ba00e78ce0cda4388e203cc38c79faa0300aa6a0003a0a2800028a28a00a2a000 _ [s378,s377,s415] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h378,h377,h415⟩

end Seven257Post31Only61
