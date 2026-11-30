import Seven257Restricted
import Seven257Post31BothG1
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s6 : S := (1664,[13,37,191,487,1531],32)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h6 : ¬Seed257Restricted.possible {37,61} s6 := by
  apply Seed257Restricted.cut {37,61} 18 0xe289e628282822882260a68828880f98292898333838a00a300a26890 _ [s5] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h5

def s7 : S := (15608,[1523,1663,1951,3547,8191],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h7 : ¬Seed257Restricted.possible {37,61} s7 := by
  apply Seed257Restricted.cut {37,61} 15 0x29e6383e0e320c298a22730f800e326338c3c0a639c38c7e338680a362c80e38281c3ce0e280e31ce00a4e08 _ [] (by decide +kernel)
  simp

def s8 : S := (262112,[13,761,1951,3547,131071,262111],67)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h8 : ¬Seed257Restricted.possible {37,61} s8 := by
  apply Seed257Restricted.cut {37,61} 12 0x39ca628d0e78e0c8a6228803ca1ca87028e30a800f8d290a6839ca132872898a139ca281a4a0388a0880 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
