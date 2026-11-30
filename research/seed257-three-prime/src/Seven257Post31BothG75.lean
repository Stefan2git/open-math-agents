import Seven257Restricted
import Seven257Post31BothG74
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s225 : S := (1532,[3,13,37,61,127,1531],30)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h225 : ¬Seed257Restricted.possible {37,61} s225 := by
  apply Seed257Restricted.cut {37,61} 18 0xa389e0a08299a9e0e92802288e28c89820e227c2ea818280cb832229a328ca0003a02888e31cac2a00a0000 _ [s224] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h224

def s226 : S := (524288,[61,383,1523,30781,131071,524287],72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h226 : ¬Seed257Restricted.possible {37,61} s226 := by
  apply Seed257Restricted.cut {37,61} 12 0x38b1aa0a33812a0e280a24a21a429a00a62a0e0e12e30e224a3262e928803a0a20a2380398a0a20c28888d00 _ [] (by decide +kernel)
  simp

def s227 : S := (1524,[13,37,61,383,1523],30)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h227 : ¬Seed257Restricted.possible {37,61} s227 := by
  apply Seed257Restricted.cut {37,61} 14 0xa27a28928280b2890a42a0a08e21a40adb329e20ce40a4a3828a4e1a780a429038d0a4 _ [s226] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h226

end Seven257Post31Both
