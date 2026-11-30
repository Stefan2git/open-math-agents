import Seven257Restricted
import Seven257Post31Only61G113
import Seven257Post31Only61G114
import Seven257Post31Only61G115
import Seven257Post31Only61G117
import Seven257Post31Only61G118
import Seven257Post31Only61G121
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s366 : S := (608,[19,47,103,383,487],30)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h366 : ¬Seed257Restricted.possible {37,61} s366 := by
  apply Seed257Restricted.cut {37,61} 17 0xa26a24a38832a69690292a1a82a00688a220a1a4803a48ca00288e2821da4ce0a20ca232020 _ [s354,s347,s353] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h354,h347,h353⟩

def s367 : S := (384,[19,61,47,103,383],27)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h367 : ¬Seed257Restricted.possible {37,61} s367 := by
  apply Seed257Restricted.cut {37,61} 19 0xb2287e0e230e233a03a00a1e28270a26281ce0e203028dba2280a288a002a828060ca262280a2884000 _ [s346,s345,s341,s340,s344,s366,s365] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h346,h345,h341,h340,h344,h366,h365⟩

def s368 : S := (488,[19,61,103,281],21)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h368 : ¬Seed257Restricted.possible {37,61} s368 := by
  apply Seed257Restricted.cut {37,61} 15 0x2a0a7a8038a202a0ce328280808e83a0a022987a0a2882702280a08a2232228629a0a028688983880e20 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
