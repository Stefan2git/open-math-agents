import Seven257Restricted
import Seven257Post31Only61G46
import Seven257Post31Only61G47
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s144 : S := (131072,[13,127,751,1951,4831,8191,24571,131071],84)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h144 : ¬Seed257Restricted.possible {37,61} s144 := by
  apply Seed257Restricted.cut {37,61} 11 0x3ce0a393b8028a006ca6e8380e92c002a1a28e338c02a80300 _ [s142,s143] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h142,h143⟩

def s145 : S := (8192,[13,127,751,1951,4831,6143,8191],65)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h145 : ¬Seed257Restricted.possible {37,61} s145 := by
  apply Seed257Restricted.cut {37,61} 13 0xe288a07ce28a04a22902a0a29288e00a2882a12880e8a0000a24 _ [s141,s140,s144] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h141,h140,h144⟩

def s146 : S := (6144,[3,13,127,751,1951,4831],41)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h146 : ¬Seed257Restricted.possible {37,61} s146 := by
  apply Seed257Restricted.cut {37,61} 17 0x389a60a63728222888288882837a089e2b08439a7a210b42a18a00e22880 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
