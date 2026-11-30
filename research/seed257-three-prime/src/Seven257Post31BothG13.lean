import Seven257Restricted
import Seven257Post31BothG12
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s39 : S := (524288,[3,13,127,887,15583,524221,524287],70)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h39 : ¬Seed257Restricted.possible {37,61} s39 := by
  apply Seed257Restricted.cut {37,61} 18 0x2ca08a0a6a1ca0a869f0aa000f38cc69a33893ca2288a28300a3a082e20a22880a2a380a38aa020000000 _ [] (by decide +kernel)
  simp

def s40 : S := (524222,[3,13,127,887,15583,262111],50)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h40 : ¬Seed257Restricted.possible {37,61} s40 := by
  apply Seed257Restricted.cut {37,61} 14 0x29a98280ab280e02a82b1cc0a6782b00a689a69c0288de74cae00a3b0028e8000e2ccc0 _ [] (by decide +kernel)
  simp

def s41 : S := (262112,[3,13,127,887,8191,15583],45)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h41 : ¬Seed257Restricted.possible {37,61} s41 := by
  apply Seed257Restricted.cut {37,61} 13 0xa68298c2b0a2280a20382b88380ae20e02ab00ac280e0a2a02828300a28800 _ [s38] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h38

end Seven257Post31Both
