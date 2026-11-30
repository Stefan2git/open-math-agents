import Seven257Restricted
import Seven257Post31BothG49
import Seven257Post31BothG50
import Seven257Post31BothG62
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s189 : S := (1048448,[3,61,383,1663,8191,75181],52)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h189 : ¬Seed257Restricted.possible {37,61} s189 := by
  apply Seed257Restricted.cut {37,61} 16 0x2ce27282c322889828a80b1a80a8693298690a9882828b1de8ca080b280a820ce2820a000 _ [] (by decide +kernel)
  simp

def s190 : S := (75182,[3,61,383,1663,8191,37591],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h190 : ¬Seed257Restricted.possible {37,61} s190 := by
  apply Seed257Restricted.cut {37,61} 12 0x29e0a31e8f1fdc0298a0a1a8328803ca6382802898e2223688980a800b68de980e82c028a4a20a30a28000 _ [s188,s187] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h188,h187⟩

def s191 : S := (37592,[3,37,61,127,383,1663,8191],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h191 : ¬Seed257Restricted.possible {37,61} s191 := by
  apply Seed257Restricted.cut {37,61} 16 0xa2938a738c380e380e092883882a3324e78e08388930e98389a6980e230e090a22a8300ea82028000 _ [s150,s149,s152] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h150,h149,h152⟩

end Seven257Post31Both
