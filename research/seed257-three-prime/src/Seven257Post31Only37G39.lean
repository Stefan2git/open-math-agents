import Seven257Restricted
import Seven257Post31Only37G36
import Seven257Post31Only37G37
import Seven257Post31Only37G38
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s117 : S := (9344,[13,73,127,191,6143,7933,8191],59)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h117 : ¬Seed257Restricted.possible {37,61} s117 := by
  apply Seed257Restricted.cut {37,61} 15 0x28a798c3c8029a680e8e433888c28898a00a2280a22138ce0899ce0f28288000 _ [s114,s110,s113,s115] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h114,h110,h113,h115⟩

def s118 : S := (8192,[13,73,127,191,6143,7933,8191],59)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h118 : ¬Seed257Restricted.possible {37,61} s118 := by
  apply Seed257Restricted.cut {37,61} 15 0x2cb0a1e27e269802933d38ca2038a4a0a24e4e3280c0ea0733a03cc338c8300 _ [s117,s116] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h117,h116⟩

def s119 : S := (121454,[127,191,3967,16381,24571,121453],68)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h119 : ¬Seed257Restricted.possible {37,61} s119 := by
  apply Seed257Restricted.cut {37,61} 13 0x38a9ccab00a0388e30e0e880f429a628877380a283388ce00298a21a5ccc388e0890 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
