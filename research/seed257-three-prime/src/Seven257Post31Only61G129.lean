import Seven257Restricted
import Seven257Post31Only61G128
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s387 : S := (183488,[61,47,103,8191,49141,154591],60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h387 : ¬Seed257Restricted.possible {37,61} s387 := by
  apply Seed257Restricted.cut {37,61} 16 0xa2632388a1ca00b3983e838ca00e48fa0e2882a003a6620e880a20392de0a320000 _ [s385,s384,s386] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h385,h384,h386⟩

def s388 : S := (54001664,[103,4831,8191,131071,499711,770047,1048573,50320351],129)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h388 : ¬Seed257Restricted.possible {37,61} s388 := by
  apply Seed257Restricted.cut {37,61} 14 0x29a839c2a780e70839f8c0f8390ce00a8386328a30a231cca038de0e690a30e3280398a0a20a32828801ca60 _ [] (by decide +kernel)
  simp

def s389 : S := (50320352,[103,4831,131071,499711,524287,770047,1048447,1572511],130)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h389 : ¬Seed257Restricted.possible {37,61} s389 := by
  apply Seed257Restricted.cut {37,61} 15 0x3e0e70e27929b8d0e6286a72843a8a000e237288a10e4a60288a03880 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
