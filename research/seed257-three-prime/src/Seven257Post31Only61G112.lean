import Seven257Restricted
import Seven257Post31Only61G111
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s336 : S := (195968,[103,1531,6007,8191,15607,19423,131071],84)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h336 : ¬Seed257Restricted.possible {37,61} s336 := by
  apply Seed257Restricted.cut {37,61} 15 0xa7828833a18a1a2698d299ca24e887284a240e2688d9a6029e0e2038c0f838293880a220a228228838200 _ [s335] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h335

def s337 : S := (131072,[103,1531,6007,8191,15607,19423,131071],84)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h337 : ¬Seed257Restricted.possible {37,61} s337 := by
  apply Seed257Restricted.cut {37,61} 12 0xe83838c288c73a8853a63289e0a630e38a03e010b64e23200 _ [s336] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h336

def s338 : S := (15608,[103,607,1531,6007,8191,15607],62)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h338 : ¬Seed257Restricted.possible {37,61} s338 := by
  apply Seed257Restricted.cut {37,61} 14 0x29a7d8390a6838ca0e081bce3320288f8820f8823880e22203a620e230e0e32002990 _ [s334,s337] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h334,h337⟩

end Seven257Post31Only61
