import Seven257Restricted
import Seven257Post31BothG9
import Seven257Post31BothG12
import Seven257Post31BothG14
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s45 : S := (6144,[13,127,487,887,6143],38)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h45 : ¬Seed257Restricted.possible {37,61} s45 := by
  apply Seed257Restricted.cut {37,61} 14 0x3a380e7298c3a232880a6802820a823a60e0299a60a338382880e23880bc280d28290 _ [] (by decide +kernel)
  simp

def s46 : S := (888,[3,13,127,487,887],27)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h46 : ¬Seed257Restricted.possible {37,61} s46 := by
  apply Seed257Restricted.cut {37,61} 17 0x289bca0088e20e23826380af0288a7a0a620a3093a208a2828a0e0280e888a820000a639810a600 _ [s29,s37,s44,s45] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h29,h37,h44,h45⟩

def s47 : S := (762,[3,13,37,487,761],25)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h47 : ¬Seed257Restricted.possible {37,61} s47 := by
  apply Seed257Restricted.cut {37,61} 15 0x28da0a2a03e80a4e70b0a98a6083a3828388e238a22028a0ae000a8a00000 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
