import Seven257Restricted
import Seven257Post31Only61G22
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s69 : S := (67108352,[127,19423,573763,1048447,1048573,7995391,54493183,67108351],151)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h69 : ¬Seed257Restricted.possible {37,61} s69 := by
  apply Seed257Restricted.cut {37,61} 13 0x2e0e33f83303a210b8c3388a0c0e38a02a01fe30e3738388a0a0a3000a698338a0a21b0f00 _ [] (by decide +kernel)
  simp

def s70 : S := (6758432,[61,127,1663,19423,131071,573763,1048447,1048573],110)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h70 : ¬Seed257Restricted.possible {37,61} s70 := by
  apply Seed257Restricted.cut {37,61} 17 0xe39c82892982827e79e28039e690fcce302a02a0c02e0a0a21f00f0c33800a7cb10 _ [s67,s68,s69] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h67,h68,h69⟩

def s71 : S := (1048574,[61,127,1663,19423,131071,524287,573763,1048447],109)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h71 : ¬Seed257Restricted.possible {37,61} s71 := by
  apply Seed257Restricted.cut {37,61} 16 0x29e0a60a6284f282882934f98e033e30e30e3688ca0a28030a3038e0288a0c3a60a630a4a228280e8038e00 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
