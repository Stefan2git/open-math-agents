import Seven257Restricted
import Seven257Post31Only37G60
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s183 : S := (388112,[3,31,16381,131071,242797,388111],70)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h183 : ¬Seed257Restricted.possible {37,61} s183 := by
  apply Seed257Restricted.cut {37,61} 12 0xa733da638270c29a60e428f1289ca2674a63824a22288e0869028a038a70a280a00 _ [s182] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h182

def s184 : S := (33292034,[3,127,191,16381,131071,242797,507901,1048573],100)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h184 : ¬Seed257Restricted.possible {37,61} s184 := by
  apply Seed257Restricted.cut {37,61} 11 0x38a6838ce0e0738e3039a0e287a1283b0a28c038e8000e298a8280a28e28a0b0000 _ [] (by decide +kernel)
  simp

def s185 : S := (507902,[3,127,191,16381,131071,242797,507901],80)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h185 : ¬Seed257Restricted.possible {37,61} s185 := by
  apply Seed257Restricted.cut {37,61} 15 0xe8398a1ce780a2028ba203e80a90aa0a802a28000a780e8800a3a92804ee00 _ [s184] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h184

end Seven257Post31Only37
