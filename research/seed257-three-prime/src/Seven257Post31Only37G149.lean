import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s447 : S := (6144,[3,31,73,383,823],27)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h447 : ¬Seed257Restricted.possible {37,61} s447 := by
  apply Seed257Restricted.cut {37,61} 19 0x29f3e320ca0338838cc288a0260cf98c83283e0a20e382806a82a002da800a3ac2800a280 _ [] (by decide +kernel)
  simp

def s448 : S := (786432,[3,383,823,3967,8191,149503,524287],77)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h448 : ¬Seed257Restricted.possible {37,61} s448 := by
  apply Seed257Restricted.cut {37,61} 11 0x3e80fc68e81b40fc6a1a43a80a80a82800e738388e06a028a028a0a2028a0a0a22800e3383880 _ [] (by decide +kernel)
  simp

def s449 : S := (149504,[3,383,823,3967,8191,149503],58)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h449 : ¬Seed257Restricted.possible {37,61} s449 := by
  apply Seed257Restricted.cut {37,61} 15 0xe38a698298a00e98e0e30a038e38c298c3e20e231a2260e363800e33388d8c38ce00388a08a2000 _ [s448] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h448

end Seven257Post31Only37
