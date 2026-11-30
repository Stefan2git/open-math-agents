import Seven257Restricted
import Seven257Post31Only61G96
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s291 : S := (183488,[13,127,8191,28927,131071,183487],69)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h291 : ¬Seed257Restricted.possible {37,61} s291 := by
  apply Seed257Restricted.cut {37,61} 17 0x39a6780a6698a1a68a07f2903a1a288280a62a1a40a82038e129298028a220388e22288080 _ [] (by decide +kernel)
  simp

def s292 : S := (101504,[47,127,8191,28927,101503],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h292 : ¬Seed257Restricted.possible {37,61} s292 := by
  apply Seed257Restricted.cut {37,61} 12 0x39f920f8220a78cce0e720e221280a7e6200fa03838ce083890 _ [] (by decide +kernel)
  simp

def s293 : S := (28928,[13,61,47,127,8191,28927],46)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h293 : ¬Seed257Restricted.possible {37,61} s293 := by
  apply Seed257Restricted.cut {37,61} 14 0x3a263a1282882aa02a007e8ba280a0000e288a0e8802a0028a82a00a0a8b0200e2232838a0800 _ [s289,s290,s291,s292] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h289,h290,h291,h292⟩

end Seven257Post31Only61
