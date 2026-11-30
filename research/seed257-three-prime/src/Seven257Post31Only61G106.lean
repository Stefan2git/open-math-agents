import Seven257Restricted
import Seven257Post31Only61G105
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s318 : S := (783422,[61,103,6007,8191,131071,155383,783421],88)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h318 : ¬Seed257Restricted.possible {37,61} s318 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e638ca0c38d8a029c83e20a0389f3838690a224a62882800e98ce6383843ec00a279cc28a0a10 _ [] (by decide +kernel)
  simp

def s319 : S := (4194272,[61,103,6007,8191,155383,391711,524287,4194271],111)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h319 : ¬Seed257Restricted.possible {37,61} s319 := by
  apply Seed257Restricted.cut {37,61} 14 0x299ce83e293280e3cc3ca60a203382880e33800fe0e1e6439cf038e828288028898e28380e88038e2a0a000 _ [] (by decide +kernel)
  simp

def s320 : S := (391712,[61,103,6007,8191,12241,131071,155383],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h320 : ¬Seed257Restricted.possible {37,61} s320 := by
  apply Seed257Restricted.cut {37,61} 16 0x3a79c8830e4e988ce0c28880fe0a43a60389288382880a262803e20e0e0e0a22038880 _ [s315,s317] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h315,h317⟩

end Seven257Post31Only61
