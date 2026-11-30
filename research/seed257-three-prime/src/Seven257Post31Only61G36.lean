import Seven257Restricted
import Seven257Post31Only61G35
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s108 : S := (131072,[13,47,127,191,487,19423],43)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h108 : ¬Seed257Restricted.possible {37,61} s108 := by
  apply Seed257Restricted.cut {37,61} 12 0x38e680a320a8238f838388a0388a200a880a8a02c00a222a00 _ [] (by decide +kernel)
  simp

def s109 : S := (463748,[13,47,127,191,607,15583],43)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h109 : ¬Seed257Restricted.possible {37,61} s109 := by
  apply Seed257Restricted.cut {37,61} 14 0x2a230a2290bb802ce6e0028a2c10a690ff2a810a8b08c2898f0e28a0e1ca682e0a28c00000a27fa300eac000 _ [] (by decide +kernel)
  simp

def s110 : S := (608,[13,19,47,127,191,487],33)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h110 : ¬Seed257Restricted.possible {37,61} s110 := by
  apply Seed257Restricted.cut {37,61} 22 0xec8668c8da660e2029b93a24e3770299cca6622330a0e22038ca08e20c32880e26338380a22380e200e84 _ [s105] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h105

end Seven257Post31Only61
