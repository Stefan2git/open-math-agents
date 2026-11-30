import Seven257Restricted
import Seven257Post31Only61G5
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s18 : S := (6008,[127,751,1213,1663,1951,3061],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h18 : ¬Seed257Restricted.possible {37,61} s18 := by
  apply Seed257Restricted.cut {37,61} 19 0xe93c38699e3383c2887038d2288da27d2820a623038a2079280e30a20c _ [s15] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h15

def s19 : S := (1214,[13,61,127,383,751,1213],41)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h19 : ¬Seed257Restricted.possible {37,61} s19 := by
  apply Seed257Restricted.cut {37,61} 22 0x28889f282822988ca0a1a60c298c8c29a4ca08e20e04a60a038c80ce20e238282882822288882832880e0 _ [s18,s17] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h18,h17⟩

def s20 : S := (131072,[487,1531,6007,8191,19423,26407,131071],87)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h20 : ¬Seed257Restricted.possible {37,61} s20 := by
  apply Seed257Restricted.cut {37,61} 15 0x28da629ce3039e0e30e30389298798ce0e0a21c0e2678d8290e0a7ce328380a31cca0a093988c80 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
