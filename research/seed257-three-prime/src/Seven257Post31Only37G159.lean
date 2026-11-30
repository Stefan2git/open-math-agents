import Seven257Restricted
import Seven257Post31Only37G152
import Seven257Post31Only37G153
import Seven257Post31Only37G154
import Seven257Post31Only37G157
import Seven257Post31Only37G158
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s477 : S := (720948,[3,73,383,823,3967,8191,131071,524287],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h477 : ¬Seed257Restricted.possible {37,61} s477 := by
  apply Seed257Restricted.cut {37,61} 16 0xae0f83289a6203b43c3ca003e80fa0380a4e700e22837c00e3733ce4a2384ce02890e384e228a0a00000 _ [s472,s462,s458,s459,s461,s471,s475,s474,s476] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h472,h462,h458,h459,h461,h471,h475,h474,h476⟩

def s478 : S := (524288,[3,73,383,823,3967,8191,131071,524287],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h478 : ¬Seed257Restricted.possible {37,61} s478 := by
  apply Seed257Restricted.cut {37,61} 14 0xa7cc2883cdcc329f8288c3a0cc228203888299a83e0e039e60c22820cf39233838376888a0a20a19800 _ [s477] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h477

def s479 : S := (316032,[3,73,383,823,3967,8191,131071],64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h479 : ¬Seed257Restricted.possible {37,61} s479 := by
  apply Seed257Restricted.cut {37,61} 14 0xa79838d2888ca03a0e0a20a18ca0a20ca662998398e03cdce0e3038c288ce2380a000 _ [s478] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h478

end Seven257Post31Only37
