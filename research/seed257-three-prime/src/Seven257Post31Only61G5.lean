import Seven257Restricted
import Seven257Post31Only61G0
import Seven257Post31Only61G4
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s15 : S := (15608,[127,751,1213,1663,8191,12241,15607],74)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h15 : ¬Seed257Restricted.possible {37,61} s15 := by
  apply Seed257Restricted.cut {37,61} 14 0x38e1e2e0a302e00a288693f02883039e62860ee30e43923880e22200e284 _ [s1,s14] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h1,h14⟩

def s16 : S := (33292034,[127,1213,1663,6007,12241,15607,131071,16777183],105)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h16 : ¬Seed257Restricted.possible {37,61} s16 := by
  apply Seed257Restricted.cut {37,61} 11 0x3ea00e38b82802a800ea03a20a038d0f3c0f838a038cb0f06a30a88139a469ce8029e0e690b887a40e82c00 _ [] (by decide +kernel)
  simp

def s17 : S := (131072,[127,1213,1663,6007,12241,15607,131071],81)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h17 : ¬Seed257Restricted.possible {37,61} s17 := by
  apply Seed257Restricted.cut {37,61} 12 0xa8f03a8028a380f9c8e728028a8a002a0a80028a830aa0c0ec83b283013f738313a08e1e2838e003cb10 _ [s16] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h16

end Seven257Post31Only61
