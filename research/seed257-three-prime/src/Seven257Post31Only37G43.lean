import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s129 : S := (16777184,[13,73,127,4583,16381,63463,131071,16777183],96)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h129 : ¬Seed257Restricted.possible {37,61} s129 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e62868b0ea6038a0a429e84ad0b2800a60e333a0e0a3284a0388a23000a38388a0e328c00 _ [] (by decide +kernel)
  simp

def s130 : S := (63464,[13,73,127,4583,16381,63463],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h130 : ¬Seed257Restricted.possible {37,61} s130 := by
  apply Seed257Restricted.cut {37,61} 12 0xfa6203ce2880e3029a90298a1e80a28038e0a628288a200a28f001ce372832a0862380 _ [s129] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h129

def s131 : S := (16382,[13,73,127,4583,7933,16381],52)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h131 : ¬Seed257Restricted.possible {37,61} s131 := by
  apply Seed257Restricted.cut {37,61} 16 0xe2838a6d1a84b60a282c28807b0c338a4a0268c9839e298a02a0693873820a4e22800 _ [s130] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h130

end Seven257Post31Only37
