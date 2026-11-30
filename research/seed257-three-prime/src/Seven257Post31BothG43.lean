import Seven257Restricted
import Seven257Post31BothG35
import Seven257Post31BothG42
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s129 : S := (48768,[383,1951,8191,30781,48767],59)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h129 : ¬Seed257Restricted.possible {37,61} s129 := by
  apply Seed257Restricted.cut {37,61} 14 0xa288329a0e8298ce63028988ca02884a792a0a0e0828890a7388a08392888800 _ [s128] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h128

def s130 : S := (16382,[3,127,383,1951,8191,15391],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h130 : ¬Seed257Restricted.possible {37,61} s130 := by
  apply Seed257Restricted.cut {37,61} 15 0xa328f88890388c8ce0a22c8a208e20a2222880028888ce0e288c8a20e2200a2a0000e28788e0a21a282840 _ [s105,s127,s129] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h105,h127,h129⟩

def s131 : S := (15392,[3,127,383,1951,8191,15391],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h131 : ¬Seed257Restricted.possible {37,61} s131 := by
  apply Seed257Restricted.cut {37,61} 17 0xa92839b9f6c03a8828793cdf8ce1290edc0f4a8a20a2a013a380a4e3328028a2a002da000ae0000 _ [s130] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h130

end Seven257Post31Both
