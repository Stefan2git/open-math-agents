import Seven257Restricted
import Seven257Post31BothG28
import Seven257Post31BothG29
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s90 : S := (262112,[3,13,15607,75181,98047,131071,262111],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h90 : ¬Seed257Restricted.possible {37,61} s90 := by
  apply Seed257Restricted.cut {37,61} 16 0xe983988e6370c298e2280a6228a82800a20b82a880280a31a242800 _ [s84,s86,s89] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h84,h86,h89⟩

def s91 : S := (3145328,[13,15607,98047,131071,196583,524287,2405791],105)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h91 : ¬Seed257Restricted.possible {37,61} s91 := by
  apply Seed257Restricted.cut {37,61} 13 0x2998e283828838c69a2039e0e0e28038ce0a2188a630e282800f80a238b0b02c0 _ [] (by decide +kernel)
  simp

def s92 : S := (499424,[13,15607,75181,98047,131071,196583],81)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h92 : ¬Seed257Restricted.possible {37,61} s92 := by
  apply Seed257Restricted.cut {37,61} 17 0xe2878a1e038d3a8a0029b280f38dae01f80f82803839cfe0e2370e4a20029e280038e30a80a2804c _ [s91] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h91

end Seven257Post31Both
