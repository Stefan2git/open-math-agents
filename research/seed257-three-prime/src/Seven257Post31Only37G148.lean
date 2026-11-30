import Seven257Restricted
import Seven257Post31Only37G146
import Seven257Post31Only37G147
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s444 : S := (47492,[73,823,8191,24571,47491],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h444 : ¬Seed257Restricted.possible {37,61} s444 := by
  apply Seed257Restricted.cut {37,61} 14 0xa227a24e220a728838ca21a2224a600a628383038e20e2230a01a2884 _ [s443] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h443

def s445 : S := (47492,[73,823,6143,16381,47491],54)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h445 : ¬Seed257Restricted.possible {37,61} s445 := by
  apply Seed257Restricted.cut {37,61} 14 0x29a228629e6228280a4a6030a4f9e6038ca2032893ce0e30a2280c29381 _ [] (by decide +kernel)
  simp

def s446 : S := (16382,[31,73,383,823,6143,8191],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h446 : ¬Seed257Restricted.possible {37,61} s446 := by
  apply Seed257Restricted.cut {37,61} 20 0x38d8e8830e3263380a6382880ce22820e4ca0038a20a80a82a000a80 _ [s441,s438,s440,s444] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h441,h438,h440,h444⟩

end Seven257Post31Only37
