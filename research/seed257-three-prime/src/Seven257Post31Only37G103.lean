import Seven257Restricted
import Seven257Post31Only37G100
import Seven257Post31Only37G102
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s309 : S := (1048448,[73,49141,97927,131071,210943,253951,524287,1048447],126)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h309 : ¬Seed257Restricted.possible {37,61} s309 := by
  apply Seed257Restricted.cut {37,61} 11 0xfe6338338ce18e30038e08ce0e33a0288038ce3280e80e288280a2438e20a0e8280a2380e20c4 _ [s308] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h308

def s310 : S := (253952,[31,73,8191,49141,97927,131071,210943],87)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h310 : ¬Seed257Restricted.possible {37,61} s310 := by
  apply Seed257Restricted.cut {37,61} 18 0x39e672869a6360289ce4e738386932980fe038ce038c29a34b038e072982998e0e3002988a2213820a224 _ [] (by decide +kernel)
  simp

def s311 : S := (210944,[31,73,103,8191,49141,97927,131071],76)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h311 : ¬Seed257Restricted.possible {37,61} s311 := by
  apply Seed257Restricted.cut {37,61} 15 0x3a7330e788392980a6282880a230e330ca233320298ca08a20e338230a00 _ [s301,s306] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h301,h306⟩

end Seven257Post31Only37
