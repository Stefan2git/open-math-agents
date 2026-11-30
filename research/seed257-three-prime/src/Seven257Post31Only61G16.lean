import Seven257Restricted
import Seven257Post31Only61G15
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s48 : S := (29024,[13,127,751,15583,29023],45)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h48 : ¬Seed257Restricted.possible {37,61} s48 := by
  apply Seed257Restricted.cut {37,61} 15 0xb2299a602e38ca0288a0a069ca24a02e7280a0a2288c28130a28828288628038ce200bb383e00a02a210 _ [s47] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h47

def s49 : S := (499424,[127,751,8191,19423,39727,131071,499423],91)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h49 : ¬Seed257Restricted.possible {37,61} s49 := by
  apply Seed257Restricted.cut {37,61} 19 0x3a61f33a79ccca1e42e30b8003cca9c2c2a0b0e00398e63880a38e00bc2e004e0e0a2288370a237830c _ [] (by decide +kernel)
  simp

def s50 : S := (16382,[13,127,191,607,751,15607,16381],61)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h50 : ¬Seed257Restricted.possible {37,61} s50 := by
  apply Seed257Restricted.cut {37,61} 15 0x3a6620e372872282879e0289e79e20e22029380e038a32882ca01a4e0a286333039a343a4a10 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
