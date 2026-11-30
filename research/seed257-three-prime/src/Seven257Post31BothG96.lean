import Seven257Restricted
import Seven257Post31BothG93
import Seven257Post31BothG95
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s288 : S := (499712,[3,37,823,8191,24571,131071,499711],76)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h288 : ¬Seed257Restricted.possible {37,61} s288 := by
  apply Seed257Restricted.cut {37,61} 16 0x298e0e0cfb81e90a4a68828288a302a003cca60b88e0398a0a0cdca038f30000 _ [s287,s286] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h287,h286⟩

def s289 : S := (524288,[37,823,8191,24571,131071,374783],74)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h289 : ¬Seed257Restricted.possible {37,61} s289 := by
  apply Seed257Restricted.cut {37,61} 16 0x388a0a4a20e1ce4a237e238928380a24e03a033ca08cce3738380e2380380f8892a998a080e20389c338e080 _ [] (by decide +kernel)
  simp

def s290 : S := (365412,[3,37,61,823,8191,24571,131071],63)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h290 : ¬Seed257Restricted.possible {37,61} s290 := by
  apply Seed257Restricted.cut {37,61} 16 0x398e60a269369e28873292878d003e6928380e98290a278a1ca27290a8438e0a60e129838000 _ [s281,s280,s288,s289] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h281,h280,h288,h289⟩

end Seven257Post31Both
