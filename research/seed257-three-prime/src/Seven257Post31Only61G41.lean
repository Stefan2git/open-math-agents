import Seven257Restricted
import Seven257Post31Only61G39
import Seven257Post31Only61G40
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s123 : S := (154592,[61,4831,6007,8191,24571,26407,131071],86)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h123 : ¬Seed257Restricted.possible {37,61} s123 := by
  apply Seed257Restricted.cut {37,61} 14 0xb8c33398c8a203a0729f8c3338c8a203a00a24e00a6633338832888880 _ [s121] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h121

def s124 : S := (26408,[61,4831,6007,8191,24571,26407],69)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h124 : ¬Seed257Restricted.possible {37,61} s124 := by
  apply Seed257Restricted.cut {37,61} 14 0xa628ca1a60a3038e30e818a630a4e0f0038c8cce208a222038c81 _ [s119,s123,s122] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h119,h123,h122⟩

def s125 : S := (24572,[61,3301,4831,6007,8191,24571],66)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h125 : ¬Seed257Restricted.possible {37,61} s125 := by
  apply Seed257Restricted.cut {37,61} 15 0xa862838e220a263a63203880e32288338834e20e22128889c0 _ [s124] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h124

end Seven257Post31Only61
