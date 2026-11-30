import Seven257Restricted
import Seven257Post31Only61G16
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s51 : S := (19424,[127,751,1951,8191,9931,19423],64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h51 : ¬Seed257Restricted.possible {37,61} s51 := by
  apply Seed257Restricted.cut {37,61} 17 0x2bee02c6c280a2818a829e0a4a830a2680283ca6830dc3837a028800a8a02cb00 _ [] (by decide +kernel)
  simp

def s52 : S := (9932,[13,127,191,607,751,1951,8191],57)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h52 : ¬Seed257Restricted.possible {37,61} s52 := by
  apply Seed257Restricted.cut {37,61} 14 0x3a6332028fe03ca0c8e00aa203888838c8038a20a0a21290fe48e2703e24e0e30688a1292980 _ [s49,s50] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h49,h50⟩

def s53 : S := (6008,[13,127,191,607,751,1951],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h53 : ¬Seed257Restricted.possible {37,61} s53 := by
  apply Seed257Restricted.cut {37,61} 17 0x38ce1a8c3a3062329a0ccc38a0388e0a20a3800b220c0e9a60a8830328288380 _ [s52,s51] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h52,h51⟩

end Seven257Post31Only61
