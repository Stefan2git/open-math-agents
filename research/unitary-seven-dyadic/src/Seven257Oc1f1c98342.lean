import Seven257Oracle
import Seven257Oc1f1c98327
import Seven257Oc1f1c98328
import Seven257Oc1f1c98334
import Seven257Oc1f1c98335
import Seven257Oc1f1c98337
import Seven257Oc1f1c98341

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s168 : S := (152,[3,13,47,61,127,151],27)
theorem h168 : Closed CapacityOracle.transition s168 := by
  apply certify 24 _ [s142,s139,s110,s114,s137,s138,s141,s150,s167] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h142,h139,h110,h114,h137,h138,h141,h150,h167⟩

def s169 : S := (499712,[13,47,61,127,28927,131071,262111],68)
theorem h169 : Closed CapacityOracle.transition s169 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s170 : S := (183488,[13,47,61,127,8191,28927,131071],63)
theorem h170 : Closed CapacityOracle.transition s170 := by
  apply certify 19 _ [s169] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h169

def s171 : S := (57854,[13,47,61,127,8191,28927],46)
theorem h171 : Closed CapacityOracle.transition s171 := by
  apply certify 20 _ [s170] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h170

end CapacityFrontier
