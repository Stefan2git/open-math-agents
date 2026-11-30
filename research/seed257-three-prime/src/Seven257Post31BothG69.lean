import Seven257Restricted
import Seven257Post31BothG49
import Seven257Post31BothG63
import Seven257Post31BothG64
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s207 : S := (31232,[3,37,61,127,383,1663,8191],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h207 : ¬Seed257Restricted.possible {37,61} s207 := by
  apply Seed257Restricted.cut {37,61} 16 0xfa0ce30a20e0a28c2a0380a00e28882803f28a23200b88eb80a002892a1ca08c3a30a0000 _ [s191,s190,s189,s192,s194] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h191,h190,h189,h192,h194⟩

def s208 : S := (8192,[3,37,61,127,383,1663],35)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h208 : ¬Seed257Restricted.possible {37,61} s208 := by
  apply Seed257Restricted.cut {37,61} 18 0xe38c983cca18a623e0a00a0a203a2840a29ba602988a0e21ce0a00a48388288929b2c40 _ [s148] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h148

def s209 : S := (7104,[61,127,383,1663,7103],41)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h209 : ¬Seed257Restricted.possible {37,61} s209 := by
  apply Seed257Restricted.cut {37,61} 12 0x3a2682820e2639a260a26288132e4c870e98c29a43cc22a0886281 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
