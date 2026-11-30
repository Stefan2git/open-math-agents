import Seven257Restricted
import Seven257Post31Only61G74
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s225 : S := (131072,[61,127,1663,4831,8191,9011,131071],75)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h225 : ¬Seed257Restricted.possible {37,61} s225 := by
  apply Seed257Restricted.cut {37,61} 13 0x3a0ce0f328838a076988980b622838e0a0a2800a98a212e0a280a7ca02a0a0e280e0a2c280000 _ [s224,s223] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h224,h223⟩

def s226 : S := (1572512,[61,1663,131071,190753,524287,1236727,1572511],107)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h226 : ¬Seed257Restricted.possible {37,61} s226 := by
  apply Seed257Restricted.cut {37,61} 14 0x28e1a4b84e330f988838ca78e0398e0e038ca0038ca00f338ce0c9ccc28933880 _ [] (by decide +kernel)
  simp

def s227 : S := (1048574,[61,1663,49141,131071,154591,190753,1048573],100)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h227 : ¬Seed257Restricted.possible {37,61} s227 := by
  apply Seed257Restricted.cut {37,61} 14 0x3e0a20a26929c38e330e2228697839280f833828c2800e33868828c878d0 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
