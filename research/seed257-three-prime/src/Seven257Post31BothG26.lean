import Seven257Restricted
import Seven257Post31BothG25
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s78 : S := (9398,[3,13,383,1951,9397],34)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h78 : ¬Seed257Restricted.possible {37,61} s78 := by
  apply Seed257Restricted.cut {37,61} 16 0xb8f820b8238288a0e0870fd2888e22882288288812888e180e2889a2380a0a2000a80a820 _ [s77] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h77

def s79 : S := (36768,[3,13,37,127,383,1951,16381],47)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h79 : ¬Seed257Restricted.possible {37,61} s79 := by
  apply Seed257Restricted.cut {37,61} 19 0x3a60f8e30a3380e3381293832a0cce038c9389824e0a0e623a082e0382e0a028a00e79aca000 _ [] (by decide +kernel)
  simp

def s80 : S := (23088,[127,383,1951,16381,23087],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h80 : ¬Seed257Restricted.possible {37,61} s80 := by
  apply Seed257Restricted.cut {37,61} 15 0x38e24a678a280de23388a203c6898380ce42898c0e233281 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
