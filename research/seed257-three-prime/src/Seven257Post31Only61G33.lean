import Seven257Restricted
import Seven257Post31Only61G31
import Seven257Post31Only61G32
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s99 : S := (573764,[61,127,191,607,751,1663,16381,524287],79)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h99 : ¬Seed257Restricted.possible {37,61} s99 := by
  apply Seed257Restricted.cut {37,61} 13 0xbe280a8f043ca4e2883838ca8000f88e0a2803a282a0000b8a062a221ca300 _ [s95,s96,s97] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h95,h96,h97⟩

def s100 : S := (499712,[127,191,607,751,1663,16381,499711],73)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h100 : ¬Seed257Restricted.possible {37,61} s100 := by
  apply Seed257Restricted.cut {37,61} 11 0x2a32a00af0388b0388b0a800a690e32872c2a60389a0ea02a028c0a3800e38e04 _ [] (by decide +kernel)
  simp

def s101 : S := (16382,[61,127,191,607,751,1663,16381],60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h101 : ¬Seed257Restricted.possible {37,61} s101 := by
  apply Seed257Restricted.cut {37,61} 16 0xa288e0a0a4e0e202a22803869a3c3a43a0e8282ba00aa004a222a880a042a0b82880b4b9a0003c00 _ [s99,s98,s100] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h99,h98,h100⟩

end Seven257Post31Only61
