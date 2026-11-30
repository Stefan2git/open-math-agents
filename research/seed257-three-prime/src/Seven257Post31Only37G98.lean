import Seven257Restricted
import Seven257Post31Only37G96
import Seven257Post31Only37G97
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s294 : S := (149504,[31,103,8191,12241,49141,131071,149503],84)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h294 : ¬Seed257Restricted.possible {37,61} s294 := by
  apply Seed257Restricted.cut {37,61} 15 0xfe20298c38e0ca0a20a038ca033888c80e23230298a0a0e0e208a2220e03a2234e0e0ce220a2230e280e300 _ [s288,s289,s293] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h288,h289,h293⟩

def s295 : S := (149504,[31,103,8191,49141,97927,149503],70)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h295 : ¬Seed257Restricted.possible {37,61} s295 := by
  apply Seed257Restricted.cut {37,61} 13 0x3889a268c839e224e26280a2080ac29ca03338830a689a0828a0a0a09e08a20288883888a0c0 _ [] (by decide +kernel)
  simp

def s296 : S := (1048574,[49141,97927,131071,253951,262111,524287,962431],120)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h296 : ¬Seed257Restricted.possible {37,61} s296 := by
  apply Seed257Restricted.cut {37,61} 17 0x3e99ccccc0e78c38a18ce20e3129f833983870e280a2662982880e283838c1e342890e4a32832270 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
