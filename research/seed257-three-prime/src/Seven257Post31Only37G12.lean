import Seven257Restricted
import Seven257Post31Only37G11
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s36 : S := (9344,[13,73,6091,6121,7927,8191],57)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h36 : ¬Seed257Restricted.possible {37,61} s36 := by
  apply Seed257Restricted.cut {37,61} 16 0x29a8228a0696928890e23281f8d8cccc8d38e828c0cce0e202890e2722880a0 _ [] (by decide +kernel)
  simp

def s37 : S := (7928,[991,6091,6121,7591],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h37 : ¬Seed257Restricted.possible {37,61} s37 := by
  apply Seed257Restricted.cut {37,61} 20 0x38ce0e20e2281ca7383389380a79829387398c388c789982328288388a0384a260c8 _ [] (by decide +kernel)
  simp

def s38 : S := (6092,[13,73,991,3061,6091],40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h38 : ¬Seed257Restricted.possible {37,61} s38 := by
  apply Seed257Restricted.cut {37,61} 17 0xba0f838c0a0a243893880e36e230a28ce804ea0a03928a20b1a690a000a6038298c8a220c0e28880 _ [s36,s35,s37] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h36,h35,h37⟩

end Seven257Post31Only37
