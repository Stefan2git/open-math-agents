import Seven257Restricted
import Seven257Post31Only61G130
import Seven257Post31Only61G131
import Seven257Post31Only61G132
import Seven257Post31Only61G133
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s402 : S := (210944,[61,47,103,4831,8191,49141,131071],72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h402 : ¬Seed257Restricted.possible {37,61} s402 := by
  apply Seed257Restricted.cut {37,61} 14 0xb336338a9e0380a2222a0a0a2000e8287a000f8f0a03e038a220a028ca20288c28ce280e80a2802c00 _ [s392,s394,s396,s398,s399] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h392,h394,h396,h398,h399⟩

def s403 : S := (4194272,[61,47,103,8191,49141,131071,154591],77)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h403 : ¬Seed257Restricted.possible {37,61} s403 := by
  apply Seed257Restricted.cut {37,61} 11 0x38e80e3288a00a8b02a0327e72c0e23c0298ca88f00ea000a6cca18c38829288a800 _ [] (by decide +kernel)
  simp

def s404 : S := (154592,[61,47,103,4831,8191,49141,131071],72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h404 : ¬Seed257Restricted.possible {37,61} s404 := by
  apply Seed257Restricted.cut {37,61} 16 0xa362883339c29e3779a4a6039a4e1c2933878e4c3e0e38832880000 _ [s402,s400,s401] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h402,h400,h401⟩

end Seven257Post31Only61
