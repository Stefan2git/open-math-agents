import Seven257Restricted
import Seven257Post31Only37G159
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s480 : S := (10113024,[3,73,383,823,131071,262111,2031103],78)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h480 : ¬Seed257Restricted.possible {37,61} s480 := by
  apply Seed257Restricted.cut {37,61} 13 0x3cac0a69a4b286b28400aa802a0a1228baa012e290398a00e2728a3000e3a302b06828c38ca230288a300 _ [] (by decide +kernel)
  simp

def s481 : S := (1685504,[3,73,383,3967,131071,262111,1685503],80)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h481 : ¬Seed257Restricted.possible {37,61} s481 := by
  apply Seed257Restricted.cut {37,61} 17 0x3e62a80e8b28003a7284a32a6828e33e9b000ba6904a870a828838f80ea00a828000a92982e829ac00000 _ [] (by decide +kernel)
  simp

def s482 : S := (131072,[3,73,383,823,3967,8191,131071],64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h482 : ¬Seed257Restricted.possible {37,61} s482 := by
  apply Seed257Restricted.cut {37,61} 16 0xe298280e3ca18a698a880a02a068893ce903a000298a68a00a0b8388a06929289800 _ [s479,s480,s481] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h479,h480,h481⟩

end Seven257Post31Only37
