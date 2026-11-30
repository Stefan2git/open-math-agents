import Seven257Restricted
import Seven257Post31Only61G86
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s261 : S := (463808,[13,47,127,8191,15583,131071,463807],75)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h261 : ¬Seed257Restricted.possible {37,61} s261 := by
  apply Seed257Restricted.cut {37,61} 17 0x299e6288a0e0a21a24e2728a20b01a2a0c38a278a2200e80288a12898a9800a238a002938c0 _ [] (by decide +kernel)
  simp

def s262 : S := (131072,[13,47,127,7247,8191,15583],52)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h262 : ¬Seed257Restricted.possible {37,61} s262 := by
  apply Seed257Restricted.cut {37,61} 11 0x2e80e838c80a37a029b6802a0ec28ca00a802ce78338a00a80fa0300a3332288288a882a200b0a8200 _ [] (by decide +kernel)
  simp

def s263 : S := (15584,[13,47,127,487,7247,8191],47)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h263 : ¬Seed257Restricted.possible {37,61} s263 := by
  apply Seed257Restricted.cut {37,61} 21 0xa68f88a1a4c2ea42e0ce02933c0293838288ca200a804a226c890b84 _ [s258] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h258

end Seven257Post31Only61
