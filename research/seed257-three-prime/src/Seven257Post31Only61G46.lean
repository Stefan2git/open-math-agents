import Seven257Restricted
import Seven257Post31Only61G45
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s138 : S := (1048574,[13,127,751,1951,24571,154591,524287,1048447],98)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h138 : ¬Seed257Restricted.possible {37,61} s138 := by
  apply Seed257Restricted.cut {37,61} 14 0x3e884a38a06d0fa01a4a6a128a0993e80ca0e800e8a1cf8e38a00a32428d29829e0e003f8a000 _ [] (by decide +kernel)
  simp

def s139 : S := (524288,[13,127,751,1951,8191,24571,154591,524287],91)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h139 : ¬Seed257Restricted.possible {37,61} s139 := by
  apply Seed257Restricted.cut {37,61} 15 0xe3a628807a60e88a204a7a628029a78dca00f28233c000a9829a4a4e2c03a8a0138a68ca300ee00a400 _ [s138,s137,s136] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h138,h137,h136⟩

def s140 : S := (262112,[13,127,751,1951,8191,24571,154591],72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h140 : ¬Seed257Restricted.possible {37,61} s140 := by
  apply Seed257Restricted.cut {37,61} 16 0xa888c2f023aa82829628800ae38028b00b30a220288ac282883301 _ [s139] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h139

end Seven257Post31Only61
