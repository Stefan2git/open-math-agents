import Seven257Restricted
import Seven257Post31Only37G28
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s87 : S := (126944,[3967,9931,16381,18541,24571],64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h87 : ¬Seed257Restricted.possible {37,61} s87 := by
  apply Seed257Restricted.cut {37,61} 14 0x3e0e0e26888cd80a2332803e0f8380a73838c690a60a220e2282300e2228281c _ [s85,s86] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h85,h86⟩

def s88 : S := (16382,[73,127,3967,6143,9931,16381],61)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h88 : ¬Seed257Restricted.possible {37,61} s88 := by
  apply Seed257Restricted.cut {37,61} 15 0xe236ca0a48ca138a630a22838284e7a4a60c38880a2030f39e4f3a30f42ca4a0a2028d3893803d38e0a080 _ [s87] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h87

def s89 : S := (1048574,[127,9343,9931,24571,126943,131071,1048447,1048573],118)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h89 : ¬Seed257Restricted.possible {37,61} s89 := by
  apply Seed257Restricted.cut {37,61} 12 0x3fe38c00a783e28e002f0ac00b783e28e002f0ac02f0ac0b2c01e2384a4a690 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
