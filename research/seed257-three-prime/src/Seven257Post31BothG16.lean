import Seven257Restricted
import Seven257Post31BothG2
import Seven257Post31BothG3
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s48 : S := (488,[3,3,13,37,61,127],21)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h48 : ¬Seed257Restricted.possible {37,61} s48 := by
  apply Seed257Restricted.cut {37,61} 19 0x29a0a0289e79e3820298ce0a20e08a2200c298a08c3838c38a0a28028a38288a2a0000 _ [s7,s10] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h7,h10⟩

def s49 : S := (8192,[37,127,1867,1951,8191],43)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h49 : ¬Seed257Restricted.possible {37,61} s49 := by
  apply Seed257Restricted.cut {37,61} 18 0x3e2287a088c82e230a7a0e0e020a2224398a260e262828739808a620ca20a038888c284 _ [] (by decide +kernel)
  simp

def s50 : S := (468,[37,61,127,467],23)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h50 : ¬Seed257Restricted.possible {37,61} s50 := by
  apply Seed257Restricted.cut {37,61} 15 0xa226289a62229380e22848380a6823898a0a0a20a808280e1 _ [s49] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h49

end Seven257Post31Both
