import Seven257Restricted
import Seven257Post31Only37G148
import Seven257Post31Only37G149
import Seven257Post31Only37G162
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s489 : S := (131072,[3,73,383,823,7933],35)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h489 : ¬Seed257Restricted.possible {37,61} s489 := by
  apply Seed257Restricted.cut {37,61} 12 0x2a08e8a24a262300f98338ca32808a228238f8a20a800a000 _ [] (by decide +kernel)
  simp

def s490 : S := (3968,[3,73,383,823,3967],34)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h490 : ¬Seed257Restricted.possible {37,61} s490 := by
  apply Seed257Restricted.cut {37,61} 15 0x3aa60db828838688d0a698a188288a13889a4380039a6298a1cce2986903a213b21c2a218a04e69a8040 _ [s488,s489] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h488,h489⟩

def s491 : S := (824,[3,31,73,383,823],27)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h491 : ¬Seed257Restricted.possible {37,61} s491 := by
  apply Seed257Restricted.cut {37,61} 17 0x2a0a20a1a7284a2788a0a2804a860e7a3270a24e038e20388e230a2288c0038a32809800 _ [s447,s446,s445,s490] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h447,h446,h445,h490⟩

end Seven257Post31Only37
