import Seven257Oracle
import Seven257Oc1f1c98344
import Seven257Oc1f1c98346

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s188 : S := (97928,[61,103,6007,8191,12241,19423],62)
theorem h188 : Closed CapacityOracle.transition s188 := by
  apply certify 15 _ [s179,s186] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h179,h186⟩

def s189 : S := (131072,[61,103,607,6007,12241,16381],58)
theorem h189 : Closed CapacityOracle.transition s189 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s190 : S := (16382,[61,103,607,6007,8191,12241],57)
theorem h190 : Closed CapacityOracle.transition s190 := by
  apply certify 17 _ [s188,s187] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h188,h187⟩

def s191 : S := (8192,[61,103,607,6007,6121,8191],56)
theorem h191 : Closed CapacityOracle.transition s191 := by
  apply certify 18 _ [s190,s189] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h190,h189⟩

end CapacityFrontier
