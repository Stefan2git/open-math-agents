import Seven257Restricted
import Seven257Post31Only61G88
import Seven257Post31Only61G91
import Seven257Post31Only61G92
import Seven257Post31Only61G94
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s285 : S := (262112,[3,13,47,127,487,4831,262111],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h285 : ¬Seed257Restricted.possible {37,61} s285 := by
  apply Seed257Restricted.cut {37,61} 16 0xa6b68328e1fa8000a7e7a6aa0002a6a8028faa800000038ce7b003a63869e6a9b408a9a800000 _ [s284] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h284

def s286 : S := (4832,[3,13,47,127,487,4831],35)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h286 : ¬Seed257Restricted.possible {37,61} s286 := by
  apply Seed257Restricted.cut {37,61} 16 0x3ca32868a3a28028a282880000bcea2680aa13a200f868a0002cd3e682d2280de3882800e26b2a80000 _ [s276,s278,s283,s285] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h276,h278,h283,h285⟩

def s287 : S := (3302,[3,13,47,127,151,487],30)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h287 : ¬Seed257Restricted.possible {37,61} s287 := by
  apply Seed257Restricted.cut {37,61} 19 0xe8886cce0a73820f39e029e0c2838c81e4c298a0383888a20a0a0000 _ [s274,s264,s273,s275,s286] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h274,h264,h273,h275,h286⟩

end Seven257Post31Only61
