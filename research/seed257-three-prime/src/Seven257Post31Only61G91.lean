import Seven257Restricted
import Seven257Post31Only61G85
import Seven257Post31Only61G86
import Seven257Post31Only61G87
import Seven257Post31Only61G88
import Seven257Post31Only61G90
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s273 : S := (8192,[13,47,127,151,487,6143,8191],54)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h273 : ¬Seed257Restricted.possible {37,61} s273 := by
  apply Seed257Restricted.cut {37,61} 16 0xa7ac63882ca330a23281fa00e2a90cca30a300002e0f0f30ca220cca1f328288c2838a082893282900 _ [s266,s270,s272] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h266,h270,h272⟩

def s274 : S := (6144,[3,13,47,127,151,487],30)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h274 : ¬Seed257Restricted.possible {37,61} s274 := by
  apply Seed257Restricted.cut {37,61} 17 0xe298e0e2e4a1fa169c0e803f3838a380280000283cfc298a028824a20f3860ce6cb280289c3380a8800 _ [s257,s263,s262,s260,s261] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h257,h263,h262,h260,h261⟩

def s275 : S := (5844,[13,47,127,151,5843],32)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h275 : ¬Seed257Restricted.possible {37,61} s275 := by
  apply Seed257Restricted.cut {37,61} 13 0x2a4f920f98e023a2080b8893e628863880e2220a20288a10a284 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
