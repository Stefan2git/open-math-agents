import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s483 : S := (1568768,[3,73,383,823,126943,524287,1048447],78)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h483 : ¬Seed257Restricted.possible {37,61} s483 := by
  apply Seed257Restricted.cut {37,61} 13 0x3b98a029a7e20a800a840be80a2039a780e20e2282038e320e628230a828383328c8c00e9a2800bb802a800 _ [] (by decide +kernel)
  simp

def s484 : S := (1048448,[3,73,383,823,126943,524287,1048447],78)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h484 : ¬Seed257Restricted.possible {37,61} s484 := by
  apply Seed257Restricted.cut {37,61} 12 0xb3a224a688938ca3003da29a681e2843ccce280a2810a783ca60e42898a0f28290a63a06928a1c03a000 _ [s483] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h483

def s485 : S := (524288,[3,73,383,823,8191,126943,524287],71)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h485 : ¬Seed257Restricted.possible {37,61} s485 := by
  apply Seed257Restricted.cut {37,61} 15 0xe298298c38629cca8c39a4a0a21c3929e69600a6a1b83338c28a042a13aa00aa002a0a0a82c000 _ [s484] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h484

end Seven257Post31Only37
