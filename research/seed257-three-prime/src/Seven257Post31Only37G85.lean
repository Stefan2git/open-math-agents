import Seven257Restricted
import Seven257Post31Only37G56
import Seven257Post31Only37G84
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s255 : S := (13578,[127,191,1663,8191,13577],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h255 : ¬Seed257Restricted.possible {37,61} s255 := by
  apply Seed257Restricted.cut {37,61} 14 0x2a4b838a8280689a00e2c83893fca02d380e4a83c28c202898a388320e28280a60a3382838838280a0a2200 _ [] (by decide +kernel)
  simp

def s256 : S := (7874,[3,31,73,127,191,1663],34)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h256 : ¬Seed257Restricted.possible {37,61} s256 := by
  apply Seed257Restricted.cut {37,61} 16 0xe778c8e088a0f282880a228ca00a2692a3a2028ac00000a69a4a4cf38038dc388a0c833a8128aa8000 _ [s170,s254,s255] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h170,h254,h255⟩

def s257 : S := (1664,[3,31,73,127,191,1663],34)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h257 : ¬Seed257Restricted.possible {37,61} s257 := by
  apply Seed257Restricted.cut {37,61} 16 0xa2ca807a80a28a800289e360cca60f8228290e32328380d8a226e2202c0a2a0a0139a28288793a2010 _ [s256] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h256

end Seven257Post31Only37
