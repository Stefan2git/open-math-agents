import Seven257Restricted
import Seven257Post31BothG35
import Seven257Post31BothG37
import Seven257Post31BothG38
import Seven257Post31BothG39
import Seven257Post31BothG40
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s123 : S := (3995648,[3,127,383,1951,8191,123121,131071],71)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h123 : ¬Seed257Restricted.possible {37,61} s123 := by
  apply Seed257Restricted.cut {37,61} 17 0x388a0e0e81a680e60e3ca0e7cca4a393822a80a0a04a038a02a0a002a222a0a0a28000a7889ca32800 _ [] (by decide +kernel)
  simp

def s124 : S := (131072,[3,127,383,1951,8191,123121],54)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h124 : ¬Seed257Restricted.possible {37,61} s124 := by
  apply Seed257Restricted.cut {37,61} 12 0x2988a27228a780a24a40a2220e882ccca730e3386880e2432a1e228a10a63239a40a2238c8e323a080100 _ [s122,s121] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h122,h121⟩

def s125 : S := (123122,[3,127,383,1951,8191,61561],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h125 : ¬Seed257Restricted.possible {37,61} s125 := by
  apply Seed257Restricted.cut {37,61} 20 0xe8298d29399c389c382888728898a600e2388f2000038a7e080a7283838228880a267298238838882800 _ [s106,s116,s113,s114,s115,s117,s118] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h106,h116,h113,h114,h115,h117,h118⟩

end Seven257Post31Both
