import Seven257Oracle
import Seven257Oc1f1c983141

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s568 : S := (92348,[127,383,8191,15607,92347],55)
theorem h568 : Closed CapacityOracle.transition s568 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s569 : S := (499424,[3,13,37,127,383,16381,499423],55)
theorem h569 : Closed CapacityOracle.transition s569 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s570 : S := (16382,[3,13,37,127,383,15607,16381],50)
theorem h570 : Closed CapacityOracle.transition s570 := by
  apply certify 23 _ [s569] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h569

def s571 : S := (15608,[3,13,37,127,383,8191,15607],49)
theorem h571 : Closed CapacityOracle.transition s571 := by
  apply certify 21 _ [s567,s568,s570] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h567,h568,h570⟩

end CapacityFrontier
