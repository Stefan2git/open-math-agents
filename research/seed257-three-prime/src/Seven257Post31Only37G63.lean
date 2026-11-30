import Seven257Restricted
import Seven257Post31Only37G61
import Seven257Post31Only37G62
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s189 : S := (3104888,[3,16381,131071,242797,253951,388111,524287],102)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h189 : ¬Seed257Restricted.possible {37,61} s189 := by
  apply Seed257Restricted.cut {37,61} 16 0xa78383838828692987a4e0a2633982a31a4a038a038a0a003889ce003ca0a30a800 _ [s188,s186,s187] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h188,h186,h187⟩

def s190 : S := (507902,[3,16381,131071,242797,253951,388111],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h190 : ¬Seed257Restricted.possible {37,61} s190 := by
  apply Seed257Restricted.cut {37,61} 17 0xf28869ca21a64a66038da220a0a60e828a4a729b2898ce03e000e78c28c28e0a0000e3869888c9a40 _ [s189] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h189

def s191 : S := (388112,[3,127,191,16381,131071,242797,253951],79)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h191 : ¬Seed257Restricted.possible {37,61} s191 := by
  apply Seed257Restricted.cut {37,61} 13 0xf838838e3689e80a630a230289288202a4a1e2888a22822ca02807f800a698298c7883398e62a1a402a8000 _ [s185] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h185

end Seven257Post31Only37
