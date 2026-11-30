import Seven257Restricted
import Seven257Post31BothG51
import Seven257Post31BothG52
import Seven257Post31BothG53
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s162 : S := (374784,[3,61,383,1663,8191,37591,131071],68)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h162 : ¬Seed257Restricted.possible {37,61} s162 := by
  apply Seed257Restricted.cut {37,61} 17 0xa7333928282888388c694a27a4e0f80e238380ca220ce0e21388a1a40288c8c38e3288ca2800bf800e0280 _ [s153,s159,s158] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h153,h159,h158⟩

def s163 : S := (14434944,[3,1663,37591,262111,524287,1568767,4194271,7995391],126)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h163 : ¬Seed257Restricted.possible {37,61} s163 := by
  apply Seed257Restricted.cut {37,61} 14 0x388ce30cf8823338a28a82a80000e37298fa82a0002ab000aa02a02a0a00a2330a82a028c288280 _ [] (by decide +kernel)
  simp

def s164 : S := (16777184,[3,61,1663,262111,1568767,4194271,4811647,16777183],121)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h164 : ¬Seed257Restricted.possible {37,61} s164 := by
  apply Seed257Restricted.cut {37,61} 14 0x38fe8038ca3328878da729a0baa00000e39ca6b003aa80028a2a00ab0000 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
