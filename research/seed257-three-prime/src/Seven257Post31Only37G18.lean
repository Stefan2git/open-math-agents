import Seven257Restricted
import Seven257Post31Only37G17
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s54 : S := (131072,[73,8191,52813,95071,97927,131071],81)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h54 : ¬Seed257Restricted.possible {37,61} s54 := by
  apply Seed257Restricted.cut {37,61} 14 0xf82932893e0e370e1cc298ce02889cce2280a233e0070e8939a43830 _ [s53] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h53

def s55 : S := (95072,[73,8191,12241,52813,95071],61)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h55 : ¬Seed257Restricted.possible {37,61} s55 := by
  apply Seed257Restricted.cut {37,61} 16 0xa636a62868280a222138de348a0c8e0c0a69cb338d398382882929389ce0c0039e0e0e0ce2220e0cc0 _ [s52,s51,s54] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h52,h51,h54⟩

def s56 : S := (24482,[73,2971,3301,8191,12241],52)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h56 : ¬Seed257Restricted.possible {37,61} s56 := by
  apply Seed257Restricted.cut {37,61} 15 0xe263a272038d8e0e08c38cc288882888cca20a0ca00e2328838a00c _ [s55] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h55

end Seven257Post31Only37
