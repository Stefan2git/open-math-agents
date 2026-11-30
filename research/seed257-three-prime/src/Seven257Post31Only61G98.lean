import Seven257Restricted
import Seven257Post31Only61G34
import Seven257Post31Only61G37
import Seven257Post31Only61G95
import Seven257Post31Only61G96
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s294 : S := (114,[3,13,19,61,47],17)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h294 : ¬Seed257Restricted.possible {37,61} s294 := by
  apply Seed257Restricted.cut {37,61} 15 0xb928e12a029a22860e202c28e09828e28a802a800029cca27280a2803a1a400e2662868a288a0029aa8000 _ [s112,s102,s111,s288,s287] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h112,h102,h111,h288,h287⟩

def s295 : S := (618,[47,487,607,617],29)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h295 : ¬Seed257Restricted.possible {37,61} s295 := by
  apply Seed257Restricted.cut {37,61} 20 0x2a0a22799c8cf980e2378e1cca263280c38cc90a3e03288c839308388a098a18a038ca0288288c84e260 _ [] (by decide +kernel)
  simp

def s296 : S := (564,[19,103,487,563],25)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h296 : ¬Seed257Restricted.possible {37,61} s296 := by
  apply Seed257Restricted.cut {37,61} 18 0x3889e378d8e4c39a7280c8a0628288288c2834a2282620a0 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
