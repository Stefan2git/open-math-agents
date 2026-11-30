import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s704 : S := (499712,[17,61,13183,40063,131071,262111],70)
theorem h704 : Closed CapacityOracle.transition s704 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s705 : S := (31232,[17,61,313,8191,13183],41)
theorem h705 : Closed CapacityOracle.transition s705 := by
  apply certify 19 _ [s704] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h704

def s706 : S := (314,[17,61,103,313],21)
theorem h706 : Closed CapacityOracle.transition s706 := by
  apply certify 17 _ [s705] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h705

def s707 : S := (15608,[17,79,127,823,8191,15607],50)
theorem h707 : Closed CapacityOracle.transition s707 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end CapacityFrontier
