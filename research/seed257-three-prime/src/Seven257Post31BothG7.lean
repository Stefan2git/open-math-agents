import Seven257Restricted
import Seven257Post31BothG6
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s21 : S := (3848,[3,13,37,487,1523],26)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h21 : ¬Seed257Restricted.possible {37,61} s21 := by
  apply Seed257Restricted.cut {37,61} 17 0xa98e2428d299b0a2630a620a2232838380a20828888838238388a08a288a02038cc8b8800 _ [s19] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h19

def s22 : S := (1524,[3,13,37,487,1523],26)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h22 : ¬Seed257Restricted.possible {37,61} s22 := by
  apply Seed257Restricted.cut {37,61} 18 0x2e0a6230a38380a6a01e639ca0839e4e78d8e0380e23328824a208e630ce3288e028004 _ [s21,s20] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h21,h20⟩

def s23 : S := (36038,[13,37,127,487,4603,16381],47)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h23 : ¬Seed257Restricted.possible {37,61} s23 := by
  apply Seed257Restricted.cut {37,61} 19 0x3e22e02322223e0a20e4ca266a0a3308e0a21a232838690e3282823203888a0a1c31f038a200a22a10 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
