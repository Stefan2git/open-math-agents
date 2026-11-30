import Seven257Restricted
import Seven257Post31Only37G24
import Seven257Post31Only37G25
import Seven257Post31Only37G26
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s81 : S := (312,[3,3,13,31,73,127],21)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h81 : ¬Seed257Restricted.possible {37,61} s81 := by
  apply Seed257Restricted.cut {37,61} 27 0x28a0d389a639e039e0a6328380a22880288e028833860a22670cce28388330388a220a030384a6a2a28000 _ [s77,s76,s73,s75] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h77,h76,h73,h75⟩

def s82 : S := (234,[3,3,13,31,73,127],21)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h82 : ¬Seed257Restricted.possible {37,61} s82 := by
  apply Seed257Restricted.cut {37,61} 24 0xa7f20e4e269398ca0d8a0c288882388320f839228828882833288028a2810a6803a223638a000 _ [s81,s78,s80] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h81,h78,h80⟩

def s83 : S := (8192,[3,13,73,127,191,7933,8191],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h83 : ¬Seed257Restricted.possible {37,61} s83 := by
  apply Seed257Restricted.cut {37,61} 13 0x28899ea8802a06a0a10e3728688828888292aa200aa01a8284690e2b81c0a828689629e880a028a20288b300 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
