import Seven257Restricted
import Seven257Post31BothG90
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s273 : S := (1685504,[3,37,61,131071,786271,1048447,1048573,1685503],106)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h273 : ¬Seed257Restricted.possible {37,61} s273 := by
  apply Seed257Restricted.cut {37,61} 14 0xaf0e32a20ac00a4a60398a63283a4cca0ce0a43dce700aa0e0398de28287287d0a6a12a2381b4000 _ [s272] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h272

def s274 : S := (1048574,[3,37,61,823,131071,786271,1048447,1048573],95)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h274 : ¬Seed257Restricted.possible {37,61} s274 := by
  apply Seed257Restricted.cut {37,61} 13 0xf8e0289288a1ca22870329a4e34298f8393838869ca7288039ce933a64ce72982800ab0000 _ [s273] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h273

def s275 : S := (1048574,[3,61,8191,131071,524287,786271,974431],92)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h275 : ¬Seed257Restricted.possible {37,61} s275 := by
  apply Seed257Restricted.cut {37,61} 14 0x28dc8f0e7298320e0fb42883a4a0c38a20a0a0a2202cca2028882888280a0 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
