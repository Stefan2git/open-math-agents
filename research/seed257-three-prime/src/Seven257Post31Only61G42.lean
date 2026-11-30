import Seven257Restricted
import Seven257Post31Only61G39
import Seven257Post31Only61G41
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s126 : S := (6144,[61,3301,4831,6007,6143],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h126 : ¬Seed257Restricted.possible {37,61} s126 := by
  apply Seed257Restricted.cut {37,61} 21 0xa393e23324e688e0dcc38388c832888833284a260a00a68298c8a3218a222888670298c38c8688890 _ [s125] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h125

def s127 : S := (3302,[3,61,151,751,3301],32)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h127 : ¬Seed257Restricted.possible {37,61} s127 := by
  apply Seed257Restricted.cut {37,61} 19 0x3888c88afe92a002ac0038eaa0812a413a21a429829888388280a223288280288888e0a800 _ [s118,s126] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h118,h126⟩

def s128 : S := (4832,[751,2927,3301,4831],41)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h128 : ¬Seed257Restricted.possible {37,61} s128 := by
  apply Seed257Restricted.cut {37,61} 18 0x299a24ca1ce63798e08e2782893298cc8c8393384a2223222870a0298c980 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
