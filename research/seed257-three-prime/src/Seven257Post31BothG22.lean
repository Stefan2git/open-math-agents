import Seven257Restricted
import Seven257Post31BothG21
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s66 : S := (444,[3,13,61,127,443],23)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h66 : ¬Seed257Restricted.possible {37,61} s66 := by
  apply Seed257Restricted.cut {37,61} 18 0xa88c23888be08c329838203e33320a6230e02888a0cc6298a0a0a20838884 _ [s65] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h65

def s67 : S := (49142,[37,61,383,16381,24571,26407],59)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h67 : ¬Seed257Restricted.possible {37,61} s67 := by
  apply Seed257Restricted.cut {37,61} 14 0x29a4e0de0a20df29a74298a89ca3301e2933329290388d388d80e226282880 _ [] (by decide +kernel)
  simp

def s68 : S := (16382,[37,61,383,3301,6143,16381],54)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h68 : ¬Seed257Restricted.possible {37,61} s68 := by
  apply Seed257Restricted.cut {37,61} 15 0xe8998c28e02868f8c2ca00e24e32832883870a4a2237a08d800e3262828288c0e3338c30 _ [s67] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h67

end Seven257Post31Both
