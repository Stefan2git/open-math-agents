import Seven257Restricted
import Seven257Post31Only61G80
import Seven257Post31Only61G81
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s246 : S := (131072,[13,61,127,8191,9661,18013],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h246 : ¬Seed257Restricted.possible {37,61} s246 := by
  apply Seed257Restricted.cut {37,61} 17 0xa89a02cce338cca20da6890a24a0a0e628383800a00e3232c8a20280 _ [s242] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h242

def s247 : S := (9662,[13,61,127,8191,9007,9661],52)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h247 : ¬Seed257Restricted.possible {37,61} s247 := by
  apply Seed257Restricted.cut {37,61} 18 0x2e9fc02e32300bc28898a08aa0213cf9e028888a029e428939aa08a220a60e48a20000a700 _ [s246,s245] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h246,h245⟩

def s248 : S := (6344,[127,563,4831,6343],37)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h248 : ¬Seed257Restricted.possible {37,61} s248 := by
  apply Seed257Restricted.cut {37,61} 13 0x398e732838730a2224a28228a23820828888930e780e830 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
