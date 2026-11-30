import Seven257Restricted
import Seven257Post31BothG18
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s57 : S := (340064,[13,127,1951,8191,10627,131071],61)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h57 : ¬Seed257Restricted.possible {37,61} s57 := by
  apply Seed257Restricted.cut {37,61} 17 0xe6288729ff0a80b280a201fe0e4ca24a0a42a207e00e28838c8e003b30f0ca200a8880 _ [s56] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h56

def s58 : S := (2658,[13,127,1951,2657],29)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h58 : ¬Seed257Restricted.possible {37,61} s58 := by
  apply Seed257Restricted.cut {37,61} 14 0xe23878e0e32381a3728e2028cbd29e038e00a400e89ca232038e2208e03ccc8ce0a00e6980a20 _ [s57] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h57

def s59 : S := (49142,[1663,15493,16381,28351,49141],65)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h59 : ¬Seed257Restricted.possible {37,61} s59 := by
  apply Seed257Restricted.cut {37,61} 12 0x3e9c2e0a6303380e72928328880a8293828883828888838881c _ [] (by decide +kernel)
  simp

end Seven257Post31Both
